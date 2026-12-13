import E01RowData00
import MixedFan73T00Sep
import MixedFan73T01Sep
import MixedFan73T02Sep
import MixedFan73T03Sep
import MixedFan73T04Sep
import MixedFan73T05Sep
import MixedFan73T06Sep
import MixedFan73T07Sep
import MixedFan73T08Sep
import MixedFan73T10Sep
import MixedFan73T11Sep
import MixedProjectedResidues

namespace SquareHex.MixedMoves.E01PhysicalPackets00
open Template
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private def p0 (t : Fin 264) : Fin 44 := (if t.val<132 then (if t.val<66 then (if t.val<33 then (if t.val<16 then (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 0 else 0) else (if t.val<3 then 0 else 1)) else (if t.val<6 then (if t.val<5 then 0 else 1) else (if t.val<7 then 0 else 1))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 2 else 0) else (if t.val<11 then 1 else 2)) else (if t.val<14 then (if t.val<13 then 1 else 2) else (if t.val<15 then 5 else 3)))) else (if t.val<24 then (if t.val<20 then (if t.val<18 then (if t.val<17 then 1 else 2) else (if t.val<19 then 5 else 3)) else (if t.val<22 then (if t.val<21 then 2 else 5) else (if t.val<23 then 3 else 6))) else (if t.val<28 then (if t.val<26 then (if t.val<25 then 4 else 2) else (if t.val<27 then 5 else 3)) else (if t.val<30 then (if t.val<29 then 6 else 4) else (if t.val<31 then 5 else (if t.val<32 then 3 else 6)))))) else (if t.val<49 then (if t.val<41 then (if t.val<37 then (if t.val<35 then (if t.val<34 then 4 else 7) else (if t.val<36 then 11 else 5)) else (if t.val<39 then (if t.val<38 then 3 else 6) else (if t.val<40 then 4 else 7))) else (if t.val<45 then (if t.val<43 then (if t.val<42 then 11 else 6) else (if t.val<44 then 4 else 7)) else (if t.val<47 then (if t.val<46 then 11 else 12) else (if t.val<48 then 8 else 6)))) else (if t.val<57 then (if t.val<53 then (if t.val<51 then (if t.val<50 then 4 else 7) else (if t.val<52 then 11 else 12)) else (if t.val<55 then (if t.val<54 then 8 else 7) else (if t.val<56 then 11 else 12))) else (if t.val<61 then (if t.val<59 then (if t.val<58 then 8 else 13) else (if t.val<60 then 9 else 7)) else (if t.val<63 then (if t.val<62 then 11 else 12) else (if t.val<64 then 8 else (if t.val<65 then 13 else 9))))))) else (if t.val<99 then (if t.val<82 then (if t.val<74 then (if t.val<70 then (if t.val<68 then (if t.val<67 then 12 else 8) else (if t.val<69 then 13 else 9)) else (if t.val<72 then (if t.val<71 then 14 else 17) else (if t.val<73 then 10 else 12))) else (if t.val<78 then (if t.val<76 then (if t.val<75 then 8 else 13) else (if t.val<77 then 9 else 14)) else (if t.val<80 then (if t.val<79 then 17 else 10) else (if t.val<81 then 13 else 9)))) else (if t.val<90 then (if t.val<86 then (if t.val<84 then (if t.val<83 then 14 else 17) else (if t.val<85 then 10 else 19)) else (if t.val<88 then (if t.val<87 then 15 else 18) else (if t.val<89 then 13 else 9))) else (if t.val<94 then (if t.val<92 then (if t.val<91 then 14 else 17) else (if t.val<93 then 10 else 19)) else (if t.val<96 then (if t.val<95 then 15 else 18) else (if t.val<97 then 14 else (if t.val<98 then 17 else 10)))))) else (if t.val<115 then (if t.val<107 then (if t.val<103 then (if t.val<101 then (if t.val<100 then 19 else 15) else (if t.val<102 then 18 else 20)) else (if t.val<105 then (if t.val<104 then 16 else 21) else (if t.val<106 then 14 else 17))) else (if t.val<111 then (if t.val<109 then (if t.val<108 then 10 else 19) else (if t.val<110 then 15 else 18)) else (if t.val<113 then (if t.val<112 then 20 else 16) else (if t.val<114 then 21 else 19)))) else (if t.val<123 then (if t.val<119 then (if t.val<117 then (if t.val<116 then 15 else 18) else (if t.val<118 then 20 else 16)) else (if t.val<121 then (if t.val<120 then 21 else 23) else (if t.val<122 then 27 else 22))) else (if t.val<127 then (if t.val<125 then (if t.val<124 then 19 else 15) else (if t.val<126 then 18 else 20)) else (if t.val<129 then (if t.val<128 then 16 else 21) else (if t.val<130 then 23 else (if t.val<131 then 27 else 22)))))))) else (if t.val<198 then (if t.val<165 then (if t.val<148 then (if t.val<140 then (if t.val<136 then (if t.val<134 then (if t.val<133 then 20 else 16) else (if t.val<135 then 21 else 23)) else (if t.val<138 then (if t.val<137 then 27 else 22) else (if t.val<139 then 28 else 24))) else (if t.val<144 then (if t.val<142 then (if t.val<141 then 25 else 20) else (if t.val<143 then 16 else 21)) else (if t.val<146 then (if t.val<145 then 23 else 27) else (if t.val<147 then 22 else 28)))) else (if t.val<156 then (if t.val<152 then (if t.val<150 then (if t.val<149 then 24 else 25) else (if t.val<151 then 23 else 27)) else (if t.val<154 then (if t.val<153 then 22 else 28) else (if t.val<155 then 24 else 25))) else (if t.val<160 then (if t.val<158 then (if t.val<157 then 29 else 26) else (if t.val<159 then 33 else 23)) else (if t.val<162 then (if t.val<161 then 27 else 22) else (if t.val<163 then 28 else (if t.val<164 then 24 else 25)))))) else (if t.val<181 then (if t.val<173 then (if t.val<169 then (if t.val<167 then (if t.val<166 then 29 else 26) else (if t.val<168 then 33 else 28)) else (if t.val<171 then (if t.val<170 then 24 else 25) else (if t.val<172 then 29 else 26))) else (if t.val<177 then (if t.val<175 then (if t.val<174 then 33 else 30) else (if t.val<176 then 34 else 28)) else (if t.val<179 then (if t.val<178 then 24 else 25) else (if t.val<180 then 29 else 26)))) else (if t.val<189 then (if t.val<185 then (if t.val<183 then (if t.val<182 then 33 else 30) else (if t.val<184 then 34 else 29)) else (if t.val<187 then (if t.val<186 then 26 else 33) else (if t.val<188 then 30 else 34))) else (if t.val<193 then (if t.val<191 then (if t.val<190 then 35 else 31) else (if t.val<192 then 29 else 26)) else (if t.val<195 then (if t.val<194 then 33 else 30) else (if t.val<196 then 34 else (if t.val<197 then 35 else 31))))))) else (if t.val<231 then (if t.val<214 then (if t.val<206 then (if t.val<202 then (if t.val<200 then (if t.val<199 then 30 else 34) else (if t.val<201 then 35 else 31)) else (if t.val<204 then (if t.val<203 then 36 else 32) else (if t.val<205 then 30 else 34))) else (if t.val<210 then (if t.val<208 then (if t.val<207 then 35 else 31) else (if t.val<209 then 36 else 32)) else (if t.val<212 then (if t.val<211 then 35 else 31) else (if t.val<213 then 36 else 32)))) else (if t.val<222 then (if t.val<218 then (if t.val<216 then (if t.val<215 then 37 else 39) else (if t.val<217 then 35 else 31)) else (if t.val<220 then (if t.val<219 then 36 else 32) else (if t.val<221 then 37 else 39))) else (if t.val<226 then (if t.val<224 then (if t.val<223 then 36 else 32) else (if t.val<225 then 37 else 39)) else (if t.val<228 then (if t.val<227 then 40 else 38) else (if t.val<229 then 36 else (if t.val<230 then 32 else 37)))))) else (if t.val<247 then (if t.val<239 then (if t.val<235 then (if t.val<233 then (if t.val<232 then 39 else 40) else (if t.val<234 then 38 else 37)) else (if t.val<237 then (if t.val<236 then 39 else 40) else (if t.val<238 then 38 else 41))) else (if t.val<243 then (if t.val<241 then (if t.val<240 then 37 else 39) else (if t.val<242 then 40 else 38)) else (if t.val<245 then (if t.val<244 then 41 else 40) else (if t.val<246 then 38 else 41)))) else (if t.val<255 then (if t.val<251 then (if t.val<249 then (if t.val<248 then 42 else 40) else (if t.val<250 then 38 else 41)) else (if t.val<253 then (if t.val<252 then 42 else 41) else (if t.val<254 then 42 else 43))) else (if t.val<259 then (if t.val<257 then (if t.val<256 then 41 else 42) else (if t.val<258 then 43 else 42)) else (if t.val<261 then (if t.val<260 then 43 else 42) else (if t.val<262 then 43 else (if t.val<263 then 43 else 43)))))))))
private theorem law0 : projection MixedFan73T00.atlas SquareHex.E01Mass.Centered.Seams.E01RowData00.tab p0 := by
  unfold projection; decide
private def pkt0 (a : Fin 264) : Packet true SquareHex.E01Mass.Centered.Seams.E01RowData00.tab (p0 a) 0 where
  size := 264
  width := _
  atlas := MixedFan73T00.atlas
  bank := MixedFan73T00Sep.bank
  checked := MixedFan73T00.checked
  separated := MixedFan73T00Sep.separated
  image := p0
  preserves := law0
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p1 (t : Fin 20) : Fin 44 := (if t.val<10 then (if t.val<5 then (if t.val<2 then (if t.val<1 then 0 else 0) else (if t.val<3 then 0 else (if t.val<4 then 1 else 0))) else (if t.val<7 then (if t.val<6 then 1 else 1) else (if t.val<8 then 2 else (if t.val<9 then 1 else 2)))) else (if t.val<15 then (if t.val<12 then (if t.val<11 then 2 else 3) else (if t.val<13 then 2 else (if t.val<14 then 3 else 3))) else (if t.val<17 then (if t.val<16 then 4 else 3) else (if t.val<18 then 4 else (if t.val<19 then 4 else 4)))))
private theorem law1 : projection MixedFan73T01.atlas SquareHex.E01Mass.Centered.Seams.E01RowData00.tab p1 := by
  unfold projection; decide
private def pkt1 (a : Fin 20) : Packet true SquareHex.E01Mass.Centered.Seams.E01RowData00.tab (p1 a) 1 where
  size := 20
  width := _
  atlas := MixedFan73T01.atlas
  bank := MixedFan73T01Sep.bank
  checked := MixedFan73T01.checked
  separated := MixedFan73T01Sep.separated
  image := p1
  preserves := law1
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p2 (t : Fin 24) : Fin 44 := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 5 else (if t.val<2 then 5 else 5)) else (if t.val<4 then 6 else (if t.val<5 then 5 else 6))) else (if t.val<9 then (if t.val<7 then 6 else (if t.val<8 then 7 else 6)) else (if t.val<10 then 7 else (if t.val<11 then 7 else 8)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 7 else (if t.val<14 then 8 else 8)) else (if t.val<16 then 9 else (if t.val<17 then 8 else 9))) else (if t.val<21 then (if t.val<19 then 9 else (if t.val<20 then 10 else 9)) else (if t.val<22 then 10 else (if t.val<23 then 10 else 10)))))
private theorem law2 : projection MixedFan73T04.atlas SquareHex.E01Mass.Centered.Seams.E01RowData00.tab p2 := by
  unfold projection; decide
private def pkt2 (a : Fin 24) : Packet true SquareHex.E01Mass.Centered.Seams.E01RowData00.tab (p2 a) 1 where
  size := 24
  width := _
  atlas := MixedFan73T04.atlas
  bank := MixedFan73T04Sep.bank
  checked := MixedFan73T04.checked
  separated := MixedFan73T04Sep.separated
  image := p2
  preserves := law2
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p3 (t : Fin 24) : Fin 44 := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 16 else (if t.val<2 then 16 else 15)) else (if t.val<4 then 16 else (if t.val<5 then 15 else 16))) else (if t.val<9 then (if t.val<7 then 14 else (if t.val<8 then 15 else 14)) else (if t.val<10 then 15 else (if t.val<11 then 13 else 14)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 13 else (if t.val<14 then 14 else 12)) else (if t.val<16 then 13 else (if t.val<17 then 12 else 13))) else (if t.val<21 then (if t.val<19 then 11 else (if t.val<20 then 12 else 11)) else (if t.val<22 then 12 else (if t.val<23 then 11 else 11)))))
private theorem law3 : projection MixedFan73T02.atlas SquareHex.E01Mass.Centered.Seams.E01RowData00.tab p3 := by
  unfold projection; decide
private def pkt3 (a : Fin 24) : Packet true SquareHex.E01Mass.Centered.Seams.E01RowData00.tab (p3 a) 1 where
  size := 24
  width := _
  atlas := MixedFan73T02.atlas
  bank := MixedFan73T02Sep.bank
  checked := MixedFan73T02.checked
  separated := MixedFan73T02Sep.separated
  image := p3
  preserves := law3
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p4 (t : Fin 20) : Fin 44 := (if t.val<10 then (if t.val<5 then (if t.val<2 then (if t.val<1 then 21 else 21) else (if t.val<3 then 18 else (if t.val<4 then 22 else 18))) else (if t.val<7 then (if t.val<6 then 22 else 17) else (if t.val<8 then 25 else (if t.val<9 then 17 else 25)))) else (if t.val<15 then (if t.val<12 then (if t.val<11 then 19 else 26) else (if t.val<13 then 19 else (if t.val<14 then 26 else 20))) else (if t.val<17 then (if t.val<16 then 24 else 20) else (if t.val<18 then 24 else (if t.val<19 then 23 else 23)))))
private theorem law4 : projection MixedFan73T03.atlas SquareHex.E01Mass.Centered.Seams.E01RowData00.tab p4 := by
  unfold projection; decide
private def pkt4 (a : Fin 20) : Packet true SquareHex.E01Mass.Centered.Seams.E01RowData00.tab (p4 a) 1 where
  size := 20
  width := _
  atlas := MixedFan73T03.atlas
  bank := MixedFan73T03Sep.bank
  checked := MixedFan73T03.checked
  separated := MixedFan73T03Sep.separated
  image := p4
  preserves := law4
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p5 (t : Fin 24) : Fin 44 := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 27 else (if t.val<2 then 27 else 28)) else (if t.val<4 then 27 else (if t.val<5 then 28 else 27))) else (if t.val<9 then (if t.val<7 then 29 else (if t.val<8 then 28 else 29)) else (if t.val<10 then 28 else (if t.val<11 then 30 else 29)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 30 else (if t.val<14 then 29 else 31)) else (if t.val<16 then 30 else (if t.val<17 then 31 else 30))) else (if t.val<21 then (if t.val<19 then 32 else (if t.val<20 then 31 else 32)) else (if t.val<22 then 31 else (if t.val<23 then 32 else 32)))))
private theorem law5 : projection MixedFan73T02.atlas SquareHex.E01Mass.Centered.Seams.E01RowData00.tab p5 := by
  unfold projection; decide
private def pkt5 (a : Fin 24) : Packet true SquareHex.E01Mass.Centered.Seams.E01RowData00.tab (p5 a) 1 where
  size := 24
  width := _
  atlas := MixedFan73T02.atlas
  bank := MixedFan73T02Sep.bank
  checked := MixedFan73T02.checked
  separated := MixedFan73T02Sep.separated
  image := p5
  preserves := law5
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p6 (t : Fin 24) : Fin 44 := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 33 else (if t.val<2 then 33 else 33)) else (if t.val<4 then 34 else (if t.val<5 then 33 else 34))) else (if t.val<9 then (if t.val<7 then 34 else (if t.val<8 then 35 else 34)) else (if t.val<10 then 35 else (if t.val<11 then 35 else 36)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 35 else (if t.val<14 then 36 else 36)) else (if t.val<16 then 37 else (if t.val<17 then 36 else 37))) else (if t.val<21 then (if t.val<19 then 37 else (if t.val<20 then 38 else 37)) else (if t.val<22 then 38 else (if t.val<23 then 38 else 38)))))
private theorem law6 : projection MixedFan73T04.atlas SquareHex.E01Mass.Centered.Seams.E01RowData00.tab p6 := by
  unfold projection; decide
private def pkt6 (a : Fin 24) : Packet true SquareHex.E01Mass.Centered.Seams.E01RowData00.tab (p6 a) 1 where
  size := 24
  width := _
  atlas := MixedFan73T04.atlas
  bank := MixedFan73T04Sep.bank
  checked := MixedFan73T04.checked
  separated := MixedFan73T04Sep.separated
  image := p6
  preserves := law6
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p7 (t : Fin 20) : Fin 44 := (if t.val<10 then (if t.val<5 then (if t.val<2 then (if t.val<1 then 43 else 43) else (if t.val<3 then 43 else (if t.val<4 then 42 else 43))) else (if t.val<7 then (if t.val<6 then 42 else 42) else (if t.val<8 then 41 else (if t.val<9 then 42 else 41)))) else (if t.val<15 then (if t.val<12 then (if t.val<11 then 41 else 40) else (if t.val<13 then 41 else (if t.val<14 then 40 else 40))) else (if t.val<17 then (if t.val<16 then 39 else 40) else (if t.val<18 then 39 else (if t.val<19 then 39 else 39)))))
private theorem law7 : projection MixedFan73T01.atlas SquareHex.E01Mass.Centered.Seams.E01RowData00.tab p7 := by
  unfold projection; decide
private def pkt7 (a : Fin 20) : Packet true SquareHex.E01Mass.Centered.Seams.E01RowData00.tab (p7 a) 1 where
  size := 20
  width := _
  atlas := MixedFan73T01.atlas
  bank := MixedFan73T01Sep.bank
  checked := MixedFan73T01.checked
  separated := MixedFan73T01Sep.separated
  image := p7
  preserves := law7
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p8 (t : Fin 16) : Fin 44 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 0 else 0) else (if t.val<3 then 0 else 1)) else (if t.val<6 then (if t.val<5 then 0 else 1) else (if t.val<7 then 0 else 1))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 0 else 1) else (if t.val<11 then 0 else 1)) else (if t.val<14 then (if t.val<13 then 0 else 1) else (if t.val<15 then 1 else 1))))
private theorem law8 : projection MixedFan73T05.atlas SquareHex.E01Mass.Centered.Seams.E01RowData00.tab p8 := by
  unfold projection; decide
private def pkt8 (a : Fin 16) : Packet true SquareHex.E01Mass.Centered.Seams.E01RowData00.tab (p8 a) 2 where
  size := 16
  width := _
  atlas := MixedFan73T05.atlas
  bank := MixedFan73T05Sep.bank
  checked := MixedFan73T05.checked
  separated := MixedFan73T05Sep.separated
  image := p8
  preserves := law8
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p9 (t : Fin 16) : Fin 44 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 5 else 5) else (if t.val<3 then 2 else 6)) else (if t.val<6 then (if t.val<5 then 2 else 6) else (if t.val<7 then 2 else 3))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 2 else 3) else (if t.val<11 then 5 else 3)) else (if t.val<14 then (if t.val<13 then 5 else 3) else (if t.val<15 then 6 else 6))))
private theorem law9 : projection MixedFan73T06.atlas SquareHex.E01Mass.Centered.Seams.E01RowData00.tab p9 := by
  unfold projection; decide
private def pkt9 (a : Fin 16) : Packet true SquareHex.E01Mass.Centered.Seams.E01RowData00.tab (p9 a) 2 where
  size := 16
  width := _
  atlas := MixedFan73T06.atlas
  bank := MixedFan73T06Sep.bank
  checked := MixedFan73T06.checked
  separated := MixedFan73T06Sep.separated
  image := p9
  preserves := law9
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p10 (t : Fin 16) : Fin 44 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 11 else 11) else (if t.val<3 then 4 else 11)) else (if t.val<6 then (if t.val<5 then 4 else 11) else (if t.val<7 then 4 else 4))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 4 else 4) else (if t.val<11 then 11 else 4)) else (if t.val<14 then (if t.val<13 then 11 else 4) else (if t.val<15 then 11 else 11))))
private theorem law10 : projection MixedFan73T08.atlas SquareHex.E01Mass.Centered.Seams.E01RowData00.tab p10 := by
  unfold projection; decide
private def pkt10 (a : Fin 16) : Packet true SquareHex.E01Mass.Centered.Seams.E01RowData00.tab (p10 a) 2 where
  size := 16
  width := _
  atlas := MixedFan73T08.atlas
  bank := MixedFan73T08Sep.bank
  checked := MixedFan73T08.checked
  separated := MixedFan73T08Sep.separated
  image := p10
  preserves := law10
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p11 (t : Fin 24) : Fin 44 := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 7 else (if t.val<2 then 7 else 12)) else (if t.val<4 then 8 else (if t.val<5 then 12 else 8))) else (if t.val<9 then (if t.val<7 then 12 else (if t.val<8 then 13 else 12)) else (if t.val<10 then 13 else (if t.val<11 then 7 else 13)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 7 else (if t.val<14 then 13 else 7)) else (if t.val<16 then 8 else (if t.val<17 then 7 else 8))) else (if t.val<21 then (if t.val<19 then 12 else (if t.val<20 then 8 else 12)) else (if t.val<22 then 8 else (if t.val<23 then 13 else 13)))))
private theorem law11 : projection MixedFan73T07.atlas SquareHex.E01Mass.Centered.Seams.E01RowData00.tab p11 := by
  unfold projection; decide
private def pkt11 (a : Fin 24) : Packet true SquareHex.E01Mass.Centered.Seams.E01RowData00.tab (p11 a) 2 where
  size := 24
  width := _
  atlas := MixedFan73T07.atlas
  bank := MixedFan73T07Sep.bank
  checked := MixedFan73T07.checked
  separated := MixedFan73T07Sep.separated
  image := p11
  preserves := law11
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p12 (t : Fin 16) : Fin 44 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 10 else 10) else (if t.val<3 then 18 else 9)) else (if t.val<6 then (if t.val<5 then 18 else 9) else (if t.val<7 then 18 else 17))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 18 else 17) else (if t.val<11 then 10 else 17)) else (if t.val<14 then (if t.val<13 then 10 else 17) else (if t.val<15 then 9 else 9))))
private theorem law12 : projection MixedFan73T06.atlas SquareHex.E01Mass.Centered.Seams.E01RowData00.tab p12 := by
  unfold projection; decide
private def pkt12 (a : Fin 16) : Packet true SquareHex.E01Mass.Centered.Seams.E01RowData00.tab (p12 a) 2 where
  size := 16
  width := _
  atlas := MixedFan73T06.atlas
  bank := MixedFan73T06Sep.bank
  checked := MixedFan73T06.checked
  separated := MixedFan73T06Sep.separated
  image := p12
  preserves := law12
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p13 (t : Fin 16) : Fin 44 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 15 else 15) else (if t.val<3 then 20 else 14)) else (if t.val<6 then (if t.val<5 then 20 else 14) else (if t.val<7 then 20 else 19))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 20 else 19) else (if t.val<11 then 15 else 19)) else (if t.val<14 then (if t.val<13 then 15 else 19) else (if t.val<15 then 14 else 14))))
private theorem law13 : projection MixedFan73T06.atlas SquareHex.E01Mass.Centered.Seams.E01RowData00.tab p13 := by
  unfold projection; decide
private def pkt13 (a : Fin 16) : Packet true SquareHex.E01Mass.Centered.Seams.E01RowData00.tab (p13 a) 2 where
  size := 16
  width := _
  atlas := MixedFan73T06.atlas
  bank := MixedFan73T06Sep.bank
  checked := MixedFan73T06.checked
  separated := MixedFan73T06Sep.separated
  image := p13
  preserves := law13
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p14 (t : Fin 16) : Fin 44 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 16 else 16) else (if t.val<3 then 27 else 16)) else (if t.val<6 then (if t.val<5 then 27 else 16) else (if t.val<7 then 27 else 27))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 27 else 27) else (if t.val<11 then 16 else 27)) else (if t.val<14 then (if t.val<13 then 16 else 27) else (if t.val<15 then 16 else 16))))
private theorem law14 : projection MixedFan73T05.atlas SquareHex.E01Mass.Centered.Seams.E01RowData00.tab p14 := by
  unfold projection; decide
private def pkt14 (a : Fin 16) : Packet true SquareHex.E01Mass.Centered.Seams.E01RowData00.tab (p14 a) 2 where
  size := 16
  width := _
  atlas := MixedFan73T05.atlas
  bank := MixedFan73T05Sep.bank
  checked := MixedFan73T05.checked
  separated := MixedFan73T05Sep.separated
  image := p14
  preserves := law14
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p15 (t : Fin 16) : Fin 44 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 21 else 21) else (if t.val<3 then 21 else 22)) else (if t.val<6 then (if t.val<5 then 21 else 22) else (if t.val<7 then 21 else 22))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 21 else 22) else (if t.val<11 then 21 else 22)) else (if t.val<14 then (if t.val<13 then 21 else 22) else (if t.val<15 then 22 else 22))))
private theorem law15 : projection MixedFan73T05.atlas SquareHex.E01Mass.Centered.Seams.E01RowData00.tab p15 := by
  unfold projection; decide
private def pkt15 (a : Fin 16) : Packet true SquareHex.E01Mass.Centered.Seams.E01RowData00.tab (p15 a) 2 where
  size := 16
  width := _
  atlas := MixedFan73T05.atlas
  bank := MixedFan73T05Sep.bank
  checked := MixedFan73T05.checked
  separated := MixedFan73T05Sep.separated
  image := p15
  preserves := law15
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p16 (t : Fin 16) : Fin 44 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 28 else 28) else (if t.val<3 then 23 else 29)) else (if t.val<6 then (if t.val<5 then 23 else 29) else (if t.val<7 then 23 else 24))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 23 else 24) else (if t.val<11 then 28 else 24)) else (if t.val<14 then (if t.val<13 then 28 else 24) else (if t.val<15 then 29 else 29))))
private theorem law16 : projection MixedFan73T06.atlas SquareHex.E01Mass.Centered.Seams.E01RowData00.tab p16 := by
  unfold projection; decide
private def pkt16 (a : Fin 16) : Packet true SquareHex.E01Mass.Centered.Seams.E01RowData00.tab (p16 a) 2 where
  size := 16
  width := _
  atlas := MixedFan73T06.atlas
  bank := MixedFan73T06Sep.bank
  checked := MixedFan73T06.checked
  separated := MixedFan73T06Sep.separated
  image := p16
  preserves := law16
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p17 (t : Fin 16) : Fin 44 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 33 else 33) else (if t.val<3 then 25 else 34)) else (if t.val<6 then (if t.val<5 then 25 else 34) else (if t.val<7 then 25 else 26))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 25 else 26) else (if t.val<11 then 33 else 26)) else (if t.val<14 then (if t.val<13 then 33 else 26) else (if t.val<15 then 34 else 34))))
private theorem law17 : projection MixedFan73T06.atlas SquareHex.E01Mass.Centered.Seams.E01RowData00.tab p17 := by
  unfold projection; decide
private def pkt17 (a : Fin 16) : Packet true SquareHex.E01Mass.Centered.Seams.E01RowData00.tab (p17 a) 2 where
  size := 16
  width := _
  atlas := MixedFan73T06.atlas
  bank := MixedFan73T06Sep.bank
  checked := MixedFan73T06.checked
  separated := MixedFan73T06Sep.separated
  image := p17
  preserves := law17
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p18 (t : Fin 24) : Fin 44 := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 30 else (if t.val<2 then 30 else 35)) else (if t.val<4 then 31 else (if t.val<5 then 35 else 31))) else (if t.val<9 then (if t.val<7 then 35 else (if t.val<8 then 36 else 35)) else (if t.val<10 then 36 else (if t.val<11 then 30 else 36)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 30 else (if t.val<14 then 36 else 30)) else (if t.val<16 then 31 else (if t.val<17 then 30 else 31))) else (if t.val<21 then (if t.val<19 then 35 else (if t.val<20 then 31 else 35)) else (if t.val<22 then 31 else (if t.val<23 then 36 else 36)))))
private theorem law18 : projection MixedFan73T07.atlas SquareHex.E01Mass.Centered.Seams.E01RowData00.tab p18 := by
  unfold projection; decide
private def pkt18 (a : Fin 24) : Packet true SquareHex.E01Mass.Centered.Seams.E01RowData00.tab (p18 a) 2 where
  size := 24
  width := _
  atlas := MixedFan73T07.atlas
  bank := MixedFan73T07Sep.bank
  checked := MixedFan73T07.checked
  separated := MixedFan73T07Sep.separated
  image := p18
  preserves := law18
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p19 (t : Fin 16) : Fin 44 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 32 else 32) else (if t.val<3 then 39 else 32)) else (if t.val<6 then (if t.val<5 then 39 else 32) else (if t.val<7 then 39 else 39))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 39 else 39) else (if t.val<11 then 32 else 39)) else (if t.val<14 then (if t.val<13 then 32 else 39) else (if t.val<15 then 32 else 32))))
private theorem law19 : projection MixedFan73T08.atlas SquareHex.E01Mass.Centered.Seams.E01RowData00.tab p19 := by
  unfold projection; decide
private def pkt19 (a : Fin 16) : Packet true SquareHex.E01Mass.Centered.Seams.E01RowData00.tab (p19 a) 2 where
  size := 16
  width := _
  atlas := MixedFan73T08.atlas
  bank := MixedFan73T08Sep.bank
  checked := MixedFan73T08.checked
  separated := MixedFan73T08Sep.separated
  image := p19
  preserves := law19
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p20 (t : Fin 16) : Fin 44 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 38 else 38) else (if t.val<3 then 41 else 37)) else (if t.val<6 then (if t.val<5 then 41 else 37) else (if t.val<7 then 41 else 40))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 41 else 40) else (if t.val<11 then 38 else 40)) else (if t.val<14 then (if t.val<13 then 38 else 40) else (if t.val<15 then 37 else 37))))
private theorem law20 : projection MixedFan73T06.atlas SquareHex.E01Mass.Centered.Seams.E01RowData00.tab p20 := by
  unfold projection; decide
private def pkt20 (a : Fin 16) : Packet true SquareHex.E01Mass.Centered.Seams.E01RowData00.tab (p20 a) 2 where
  size := 16
  width := _
  atlas := MixedFan73T06.atlas
  bank := MixedFan73T06Sep.bank
  checked := MixedFan73T06.checked
  separated := MixedFan73T06Sep.separated
  image := p20
  preserves := law20
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p21 (t : Fin 16) : Fin 44 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 42 else 42) else (if t.val<3 then 42 else 43)) else (if t.val<6 then (if t.val<5 then 42 else 43) else (if t.val<7 then 42 else 43))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 42 else 43) else (if t.val<11 then 42 else 43)) else (if t.val<14 then (if t.val<13 then 42 else 43) else (if t.val<15 then 43 else 43))))
private theorem law21 : projection MixedFan73T05.atlas SquareHex.E01Mass.Centered.Seams.E01RowData00.tab p21 := by
  unfold projection; decide
private def pkt21 (a : Fin 16) : Packet true SquareHex.E01Mass.Centered.Seams.E01RowData00.tab (p21 a) 2 where
  size := 16
  width := _
  atlas := MixedFan73T05.atlas
  bank := MixedFan73T05Sep.bank
  checked := MixedFan73T05.checked
  separated := MixedFan73T05Sep.separated
  image := p21
  preserves := law21
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p22 (t : Fin 48) : Fin 44 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 0 else (if t.val<2 then 0 else 0)) else (if t.val<4 then 0 else (if t.val<5 then 0 else 0))) else (if t.val<9 then (if t.val<7 then 0 else (if t.val<8 then 0 else 0)) else (if t.val<10 then 0 else (if t.val<11 then 0 else 0)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 0 else (if t.val<14 then 0 else 0)) else (if t.val<16 then 0 else (if t.val<17 then 0 else 0))) else (if t.val<21 then (if t.val<19 then 0 else (if t.val<20 then 0 else 0)) else (if t.val<22 then 0 else (if t.val<23 then 0 else 0))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 0 else (if t.val<26 then 0 else 0)) else (if t.val<28 then 0 else (if t.val<29 then 0 else 0))) else (if t.val<33 then (if t.val<31 then 0 else (if t.val<32 then 0 else 0)) else (if t.val<34 then 0 else (if t.val<35 then 0 else 0)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 0 else (if t.val<38 then 0 else 0)) else (if t.val<40 then 0 else (if t.val<41 then 0 else 0))) else (if t.val<45 then (if t.val<43 then 0 else (if t.val<44 then 0 else 0)) else (if t.val<46 then 0 else (if t.val<47 then 0 else 0))))))
private theorem law22 : projection MixedFan73T10.atlas SquareHex.E01Mass.Centered.Seams.E01RowData00.tab p22 := by
  unfold projection; decide
private def pkt22 (a : Fin 48) : Packet true SquareHex.E01Mass.Centered.Seams.E01RowData00.tab (p22 a) 3 where
  size := 48
  width := _
  atlas := MixedFan73T10.atlas
  bank := MixedFan73T10Sep.bank
  checked := MixedFan73T10.checked
  separated := MixedFan73T10Sep.separated
  image := p22
  preserves := law22
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p23 (t : Fin 48) : Fin 44 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 1 else (if t.val<2 then 1 else 1)) else (if t.val<4 then 2 else (if t.val<5 then 1 else 2))) else (if t.val<9 then (if t.val<7 then 1 else (if t.val<8 then 2 else 5)) else (if t.val<10 then 1 else (if t.val<11 then 2 else 5)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 1 else (if t.val<14 then 2 else 5)) else (if t.val<16 then 5 else (if t.val<17 then 1 else 2))) else (if t.val<21 then (if t.val<19 then 5 else (if t.val<20 then 5 else 2)) else (if t.val<22 then 5 else (if t.val<23 then 5 else 2))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 2 else (if t.val<26 then 5 else 5)) else (if t.val<28 then 2 else (if t.val<29 then 5 else 5))) else (if t.val<33 then (if t.val<31 then 2 else (if t.val<32 then 1 else 5)) else (if t.val<34 then 5 else (if t.val<35 then 2 else 1)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 5 else (if t.val<38 then 2 else 1)) else (if t.val<40 then 5 else (if t.val<41 then 2 else 1))) else (if t.val<45 then (if t.val<43 then 2 else (if t.val<44 then 1 else 2)) else (if t.val<46 then 1 else (if t.val<47 then 1 else 1))))))
private theorem law23 : projection MixedFan73T10.atlas SquareHex.E01Mass.Centered.Seams.E01RowData00.tab p23 := by
  unfold projection; decide
private def pkt23 (a : Fin 48) : Packet true SquareHex.E01Mass.Centered.Seams.E01RowData00.tab (p23 a) 3 where
  size := 48
  width := _
  atlas := MixedFan73T10.atlas
  bank := MixedFan73T10Sep.bank
  checked := MixedFan73T10.checked
  separated := MixedFan73T10Sep.separated
  image := p23
  preserves := law23
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p24 (t : Fin 72) : Fin 44 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 7 else 7) else (if t.val<3 then 12 else 6)) else (if t.val<6 then (if t.val<5 then 12 else 6) else (if t.val<7 then 12 else (if t.val<8 then 11 else 3)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 12 else 11) else (if t.val<12 then 3 else 7)) else (if t.val<15 then (if t.val<14 then 11 else 4) else (if t.val<16 then 3 else (if t.val<17 then 7 else 11))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 4 else 3) else (if t.val<21 then 7 else 6)) else (if t.val<24 then (if t.val<23 then 4 else 4) else (if t.val<25 then 6 else (if t.val<26 then 7 else 6)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 4 else 4) else (if t.val<30 then 6 else 12)) else (if t.val<33 then (if t.val<32 then 6 else 3) else (if t.val<34 then 4 else (if t.val<35 then 11 else 7)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 12 else 6) else (if t.val<39 then 3 else 4)) else (if t.val<42 then (if t.val<41 then 11 else 7) else (if t.val<43 then 11 else (if t.val<44 then 3 else 3)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 11 else 12) else (if t.val<48 then 11 else 3)) else (if t.val<51 then (if t.val<50 then 3 else 11) else (if t.val<52 then 12 else (if t.val<53 then 4 else 3))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 6 else 12) else (if t.val<57 then 4 else 3)) else (if t.val<60 then (if t.val<59 then 6 else 12) else (if t.val<61 then 4 else (if t.val<62 then 6 else 7)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 4 else 6) else (if t.val<66 then 7 else 11)) else (if t.val<69 then (if t.val<68 then 7 else 11) else (if t.val<70 then 7 else (if t.val<71 then 12 else 12)))))))
private theorem law24 : projection MixedFan73T11.atlas SquareHex.E01Mass.Centered.Seams.E01RowData00.tab p24 := by
  unfold projection; decide
private def pkt24 (a : Fin 72) : Packet true SquareHex.E01Mass.Centered.Seams.E01RowData00.tab (p24 a) 3 where
  size := 72
  width := _
  atlas := MixedFan73T11.atlas
  bank := MixedFan73T11Sep.bank
  checked := MixedFan73T11.checked
  separated := MixedFan73T11Sep.separated
  image := p24
  preserves := law24
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p25 (t : Fin 72) : Fin 44 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 8 else 8) else (if t.val<3 then 13 else 9)) else (if t.val<6 then (if t.val<5 then 13 else 9) else (if t.val<7 then 13 else (if t.val<8 then 14 else 17)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 13 else 14) else (if t.val<12 then 17 else 8)) else (if t.val<15 then (if t.val<14 then 14 else 19) else (if t.val<16 then 17 else (if t.val<17 then 8 else 14))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 19 else 17) else (if t.val<21 then 8 else 9)) else (if t.val<24 then (if t.val<23 then 19 else 19) else (if t.val<25 then 9 else (if t.val<26 then 8 else 9)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 19 else 19) else (if t.val<30 then 9 else 13)) else (if t.val<33 then (if t.val<32 then 9 else 17) else (if t.val<34 then 19 else (if t.val<35 then 14 else 8)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 13 else 9) else (if t.val<39 then 17 else 19)) else (if t.val<42 then (if t.val<41 then 14 else 8) else (if t.val<43 then 14 else (if t.val<44 then 17 else 17)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 14 else 13) else (if t.val<48 then 14 else 17)) else (if t.val<51 then (if t.val<50 then 17 else 14) else (if t.val<52 then 13 else (if t.val<53 then 19 else 17))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 9 else 13) else (if t.val<57 then 19 else 17)) else (if t.val<60 then (if t.val<59 then 9 else 13) else (if t.val<61 then 19 else (if t.val<62 then 9 else 8)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 19 else 9) else (if t.val<66 then 8 else 14)) else (if t.val<69 then (if t.val<68 then 8 else 14) else (if t.val<70 then 8 else (if t.val<71 then 13 else 13)))))))
private theorem law25 : projection MixedFan73T11.atlas SquareHex.E01Mass.Centered.Seams.E01RowData00.tab p25 := by
  unfold projection; decide
private def pkt25 (a : Fin 72) : Packet true SquareHex.E01Mass.Centered.Seams.E01RowData00.tab (p25 a) 3 where
  size := 72
  width := _
  atlas := MixedFan73T11.atlas
  bank := MixedFan73T11Sep.bank
  checked := MixedFan73T11.checked
  separated := MixedFan73T11Sep.separated
  image := p25
  preserves := law25
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p26 (t : Fin 48) : Fin 44 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 10 else (if t.val<2 then 10 else 18)) else (if t.val<4 then 10 else (if t.val<5 then 18 else 10))) else (if t.val<9 then (if t.val<7 then 18 else (if t.val<8 then 21 else 18)) else (if t.val<10 then 18 else (if t.val<11 then 21 else 18)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 10 else (if t.val<14 then 21 else 21)) else (if t.val<16 then 18 else (if t.val<17 then 10 else 21))) else (if t.val<21 then (if t.val<19 then 21 else (if t.val<20 then 18 else 10)) else (if t.val<22 then 21 else (if t.val<23 then 21 else 10))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 10 else (if t.val<26 then 21 else 21)) else (if t.val<28 then 10 else (if t.val<29 then 18 else 21))) else (if t.val<33 then (if t.val<31 then 21 else (if t.val<32 then 10 else 18)) else (if t.val<34 then 21 else (if t.val<35 then 21 else 10)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 18 else (if t.val<38 then 21 else 18)) else (if t.val<40 then 18 else (if t.val<41 then 21 else 18))) else (if t.val<45 then (if t.val<43 then 10 else (if t.val<44 then 18 else 10)) else (if t.val<46 then 18 else (if t.val<47 then 10 else 10))))))
private theorem law26 : projection MixedFan73T10.atlas SquareHex.E01Mass.Centered.Seams.E01RowData00.tab p26 := by
  unfold projection; decide
private def pkt26 (a : Fin 48) : Packet true SquareHex.E01Mass.Centered.Seams.E01RowData00.tab (p26 a) 3 where
  size := 48
  width := _
  atlas := MixedFan73T10.atlas
  bank := MixedFan73T10Sep.bank
  checked := MixedFan73T10.checked
  separated := MixedFan73T10Sep.separated
  image := p26
  preserves := law26
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p27 (t : Fin 48) : Fin 44 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 15 else (if t.val<2 then 15 else 20)) else (if t.val<4 then 16 else (if t.val<5 then 20 else 16))) else (if t.val<9 then (if t.val<7 then 20 else (if t.val<8 then 23 else 27)) else (if t.val<10 then 20 else (if t.val<11 then 23 else 27)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 15 else (if t.val<14 then 23 else 28)) else (if t.val<16 then 27 else (if t.val<17 then 15 else 23))) else (if t.val<21 then (if t.val<19 then 28 else (if t.val<20 then 27 else 16)) else (if t.val<22 then 28 else (if t.val<23 then 28 else 16))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 16 else (if t.val<26 then 28 else 28)) else (if t.val<28 then 16 else (if t.val<29 then 27 else 28))) else (if t.val<33 then (if t.val<31 then 23 else (if t.val<32 then 15 else 27)) else (if t.val<34 then 28 else (if t.val<35 then 23 else 15)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 27 else (if t.val<38 then 23 else 20)) else (if t.val<40 then 27 else (if t.val<41 then 23 else 20))) else (if t.val<45 then (if t.val<43 then 16 else (if t.val<44 then 20 else 16)) else (if t.val<46 then 20 else (if t.val<47 then 15 else 15))))))
private theorem law27 : projection MixedFan73T10.atlas SquareHex.E01Mass.Centered.Seams.E01RowData00.tab p27 := by
  unfold projection; decide
private def pkt27 (a : Fin 48) : Packet true SquareHex.E01Mass.Centered.Seams.E01RowData00.tab (p27 a) 3 where
  size := 48
  width := _
  atlas := MixedFan73T10.atlas
  bank := MixedFan73T10Sep.bank
  checked := MixedFan73T10.checked
  separated := MixedFan73T10Sep.separated
  image := p27
  preserves := law27
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p28 (t : Fin 48) : Fin 44 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 22 else (if t.val<2 then 22 else 22)) else (if t.val<4 then 25 else (if t.val<5 then 22 else 25))) else (if t.val<9 then (if t.val<7 then 22 else (if t.val<8 then 25 else 33)) else (if t.val<10 then 22 else (if t.val<11 then 25 else 33)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 22 else (if t.val<14 then 25 else 33)) else (if t.val<16 then 33 else (if t.val<17 then 22 else 25))) else (if t.val<21 then (if t.val<19 then 33 else (if t.val<20 then 33 else 25)) else (if t.val<22 then 33 else (if t.val<23 then 33 else 25))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 25 else (if t.val<26 then 33 else 33)) else (if t.val<28 then 25 else (if t.val<29 then 33 else 33))) else (if t.val<33 then (if t.val<31 then 25 else (if t.val<32 then 22 else 33)) else (if t.val<34 then 33 else (if t.val<35 then 25 else 22)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 33 else (if t.val<38 then 25 else 22)) else (if t.val<40 then 33 else (if t.val<41 then 25 else 22))) else (if t.val<45 then (if t.val<43 then 25 else (if t.val<44 then 22 else 25)) else (if t.val<46 then 22 else (if t.val<47 then 22 else 22))))))
private theorem law28 : projection MixedFan73T10.atlas SquareHex.E01Mass.Centered.Seams.E01RowData00.tab p28 := by
  unfold projection; decide
private def pkt28 (a : Fin 48) : Packet true SquareHex.E01Mass.Centered.Seams.E01RowData00.tab (p28 a) 3 where
  size := 48
  width := _
  atlas := MixedFan73T10.atlas
  bank := MixedFan73T10Sep.bank
  checked := MixedFan73T10.checked
  separated := MixedFan73T10Sep.separated
  image := p28
  preserves := law28
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p29 (t : Fin 72) : Fin 44 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 30 else 30) else (if t.val<3 then 35 else 29)) else (if t.val<6 then (if t.val<5 then 35 else 29) else (if t.val<7 then 35 else (if t.val<8 then 34 else 24)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 35 else 34) else (if t.val<12 then 24 else 30)) else (if t.val<15 then (if t.val<14 then 34 else 26) else (if t.val<16 then 24 else (if t.val<17 then 30 else 34))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 26 else 24) else (if t.val<21 then 30 else 29)) else (if t.val<24 then (if t.val<23 then 26 else 26) else (if t.val<25 then 29 else (if t.val<26 then 30 else 29)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 26 else 26) else (if t.val<30 then 29 else 35)) else (if t.val<33 then (if t.val<32 then 29 else 24) else (if t.val<34 then 26 else (if t.val<35 then 34 else 30)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 35 else 29) else (if t.val<39 then 24 else 26)) else (if t.val<42 then (if t.val<41 then 34 else 30) else (if t.val<43 then 34 else (if t.val<44 then 24 else 24)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 34 else 35) else (if t.val<48 then 34 else 24)) else (if t.val<51 then (if t.val<50 then 24 else 34) else (if t.val<52 then 35 else (if t.val<53 then 26 else 24))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 29 else 35) else (if t.val<57 then 26 else 24)) else (if t.val<60 then (if t.val<59 then 29 else 35) else (if t.val<61 then 26 else (if t.val<62 then 29 else 30)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 26 else 29) else (if t.val<66 then 30 else 34)) else (if t.val<69 then (if t.val<68 then 30 else 34) else (if t.val<70 then 30 else (if t.val<71 then 35 else 35)))))))
private theorem law29 : projection MixedFan73T11.atlas SquareHex.E01Mass.Centered.Seams.E01RowData00.tab p29 := by
  unfold projection; decide
private def pkt29 (a : Fin 72) : Packet true SquareHex.E01Mass.Centered.Seams.E01RowData00.tab (p29 a) 3 where
  size := 72
  width := _
  atlas := MixedFan73T11.atlas
  bank := MixedFan73T11Sep.bank
  checked := MixedFan73T11.checked
  separated := MixedFan73T11Sep.separated
  image := p29
  preserves := law29
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p30 (t : Fin 72) : Fin 44 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 31 else 31) else (if t.val<3 then 36 else 32)) else (if t.val<6 then (if t.val<5 then 36 else 32) else (if t.val<7 then 36 else (if t.val<8 then 37 else 39)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 36 else 37) else (if t.val<12 then 39 else 31)) else (if t.val<15 then (if t.val<14 then 37 else 40) else (if t.val<16 then 39 else (if t.val<17 then 31 else 37))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 40 else 39) else (if t.val<21 then 31 else 32)) else (if t.val<24 then (if t.val<23 then 40 else 40) else (if t.val<25 then 32 else (if t.val<26 then 31 else 32)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 40 else 40) else (if t.val<30 then 32 else 36)) else (if t.val<33 then (if t.val<32 then 32 else 39) else (if t.val<34 then 40 else (if t.val<35 then 37 else 31)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 36 else 32) else (if t.val<39 then 39 else 40)) else (if t.val<42 then (if t.val<41 then 37 else 31) else (if t.val<43 then 37 else (if t.val<44 then 39 else 39)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 37 else 36) else (if t.val<48 then 37 else 39)) else (if t.val<51 then (if t.val<50 then 39 else 37) else (if t.val<52 then 36 else (if t.val<53 then 40 else 39))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 32 else 36) else (if t.val<57 then 40 else 39)) else (if t.val<60 then (if t.val<59 then 32 else 36) else (if t.val<61 then 40 else (if t.val<62 then 32 else 31)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 40 else 32) else (if t.val<66 then 31 else 37)) else (if t.val<69 then (if t.val<68 then 31 else 37) else (if t.val<70 then 31 else (if t.val<71 then 36 else 36)))))))
private theorem law30 : projection MixedFan73T11.atlas SquareHex.E01Mass.Centered.Seams.E01RowData00.tab p30 := by
  unfold projection; decide
private def pkt30 (a : Fin 72) : Packet true SquareHex.E01Mass.Centered.Seams.E01RowData00.tab (p30 a) 3 where
  size := 72
  width := _
  atlas := MixedFan73T11.atlas
  bank := MixedFan73T11Sep.bank
  checked := MixedFan73T11.checked
  separated := MixedFan73T11Sep.separated
  image := p30
  preserves := law30
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p31 (t : Fin 48) : Fin 44 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 38 else (if t.val<2 then 38 else 41)) else (if t.val<4 then 38 else (if t.val<5 then 41 else 38))) else (if t.val<9 then (if t.val<7 then 41 else (if t.val<8 then 42 else 41)) else (if t.val<10 then 41 else (if t.val<11 then 42 else 41)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 38 else (if t.val<14 then 42 else 42)) else (if t.val<16 then 41 else (if t.val<17 then 38 else 42))) else (if t.val<21 then (if t.val<19 then 42 else (if t.val<20 then 41 else 38)) else (if t.val<22 then 42 else (if t.val<23 then 42 else 38))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 38 else (if t.val<26 then 42 else 42)) else (if t.val<28 then 38 else (if t.val<29 then 41 else 42))) else (if t.val<33 then (if t.val<31 then 42 else (if t.val<32 then 38 else 41)) else (if t.val<34 then 42 else (if t.val<35 then 42 else 38)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 41 else (if t.val<38 then 42 else 41)) else (if t.val<40 then 41 else (if t.val<41 then 42 else 41))) else (if t.val<45 then (if t.val<43 then 38 else (if t.val<44 then 41 else 38)) else (if t.val<46 then 41 else (if t.val<47 then 38 else 38))))))
private theorem law31 : projection MixedFan73T10.atlas SquareHex.E01Mass.Centered.Seams.E01RowData00.tab p31 := by
  unfold projection; decide
private def pkt31 (a : Fin 48) : Packet true SquareHex.E01Mass.Centered.Seams.E01RowData00.tab (p31 a) 3 where
  size := 48
  width := _
  atlas := MixedFan73T10.atlas
  bank := MixedFan73T10Sep.bank
  checked := MixedFan73T10.checked
  separated := MixedFan73T10Sep.separated
  image := p31
  preserves := law31
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p32 (t : Fin 48) : Fin 44 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 43 else (if t.val<2 then 43 else 43)) else (if t.val<4 then 43 else (if t.val<5 then 43 else 43))) else (if t.val<9 then (if t.val<7 then 43 else (if t.val<8 then 43 else 43)) else (if t.val<10 then 43 else (if t.val<11 then 43 else 43)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 43 else (if t.val<14 then 43 else 43)) else (if t.val<16 then 43 else (if t.val<17 then 43 else 43))) else (if t.val<21 then (if t.val<19 then 43 else (if t.val<20 then 43 else 43)) else (if t.val<22 then 43 else (if t.val<23 then 43 else 43))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 43 else (if t.val<26 then 43 else 43)) else (if t.val<28 then 43 else (if t.val<29 then 43 else 43))) else (if t.val<33 then (if t.val<31 then 43 else (if t.val<32 then 43 else 43)) else (if t.val<34 then 43 else (if t.val<35 then 43 else 43)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 43 else (if t.val<38 then 43 else 43)) else (if t.val<40 then 43 else (if t.val<41 then 43 else 43))) else (if t.val<45 then (if t.val<43 then 43 else (if t.val<44 then 43 else 43)) else (if t.val<46 then 43 else (if t.val<47 then 43 else 43))))))
private theorem law32 : projection MixedFan73T10.atlas SquareHex.E01Mass.Centered.Seams.E01RowData00.tab p32 := by
  unfold projection; decide
private def pkt32 (a : Fin 48) : Packet true SquareHex.E01Mass.Centered.Seams.E01RowData00.tab (p32 a) 3 where
  size := 48
  width := _
  atlas := MixedFan73T10.atlas
  bank := MixedFan73T10Sep.bank
  checked := MixedFan73T10.checked
  separated := MixedFan73T10Sep.separated
  image := p32
  preserves := law32
  back := by decide
  held := rfl
  start := a
  atState := rfl

theorem charts : ∀ a r,Nonempty (Packet true SquareHex.E01Mass.Centered.Seams.E01RowData00.tab a r) := by
  intro a r;fin_cases a <;> fin_cases r
  · exact ⟨pkt0 0⟩
  · exact ⟨pkt1 0⟩
  · exact ⟨pkt8 0⟩
  · exact ⟨pkt22 0⟩
  · exact ⟨pkt0 3⟩
  · exact ⟨pkt1 3⟩
  · exact ⟨pkt8 3⟩
  · exact ⟨pkt23 0⟩
  · exact ⟨pkt0 8⟩
  · exact ⟨pkt1 7⟩
  · exact ⟨pkt9 2⟩
  · exact ⟨pkt23 3⟩
  · exact ⟨pkt0 15⟩
  · exact ⟨pkt1 11⟩
  · exact ⟨pkt9 7⟩
  · exact ⟨pkt24 8⟩
  · exact ⟨pkt0 24⟩
  · exact ⟨pkt1 15⟩
  · exact ⟨pkt10 2⟩
  · exact ⟨pkt24 14⟩
  · exact ⟨pkt0 14⟩
  · exact ⟨pkt2 0⟩
  · exact ⟨pkt9 0⟩
  · exact ⟨pkt23 8⟩
  · exact ⟨pkt0 23⟩
  · exact ⟨pkt2 3⟩
  · exact ⟨pkt9 3⟩
  · exact ⟨pkt24 3⟩
  · exact ⟨pkt0 34⟩
  · exact ⟨pkt2 7⟩
  · exact ⟨pkt11 0⟩
  · exact ⟨pkt24 0⟩
  · exact ⟨pkt0 47⟩
  · exact ⟨pkt2 11⟩
  · exact ⟨pkt11 3⟩
  · exact ⟨pkt25 0⟩
  · exact ⟨pkt0 59⟩
  · exact ⟨pkt2 15⟩
  · exact ⟨pkt12 3⟩
  · exact ⟨pkt25 3⟩
  · exact ⟨pkt0 72⟩
  · exact ⟨pkt2 19⟩
  · exact ⟨pkt12 0⟩
  · exact ⟨pkt26 0⟩
  · exact ⟨pkt0 35⟩
  · exact ⟨pkt3 18⟩
  · exact ⟨pkt10 0⟩
  · exact ⟨pkt24 7⟩
  · exact ⟨pkt0 46⟩
  · exact ⟨pkt3 14⟩
  · exact ⟨pkt11 2⟩
  · exact ⟨pkt24 2⟩
  · exact ⟨pkt0 58⟩
  · exact ⟨pkt3 10⟩
  · exact ⟨pkt11 7⟩
  · exact ⟨pkt25 2⟩
  · exact ⟨pkt0 70⟩
  · exact ⟨pkt3 6⟩
  · exact ⟨pkt13 3⟩
  · exact ⟨pkt25 7⟩
  · exact ⟨pkt0 86⟩
  · exact ⟨pkt3 2⟩
  · exact ⟨pkt13 0⟩
  · exact ⟨pkt27 0⟩
  · exact ⟨pkt0 103⟩
  · exact ⟨pkt3 0⟩
  · exact ⟨pkt14 0⟩
  · exact ⟨pkt27 3⟩
  · exact ⟨pkt0 71⟩
  · exact ⟨pkt4 6⟩
  · exact ⟨pkt12 7⟩
  · exact ⟨pkt25 8⟩
  · exact ⟨pkt0 87⟩
  · exact ⟨pkt4 2⟩
  · exact ⟨pkt12 2⟩
  · exact ⟨pkt26 2⟩
  · exact ⟨pkt0 85⟩
  · exact ⟨pkt4 10⟩
  · exact ⟨pkt13 7⟩
  · exact ⟨pkt25 14⟩
  · exact ⟨pkt0 102⟩
  · exact ⟨pkt4 14⟩
  · exact ⟨pkt13 2⟩
  · exact ⟨pkt27 2⟩
  · exact ⟨pkt0 104⟩
  · exact ⟨pkt4 0⟩
  · exact ⟨pkt15 0⟩
  · exact ⟨pkt26 7⟩
  · exact ⟨pkt0 122⟩
  · exact ⟨pkt4 3⟩
  · exact ⟨pkt15 3⟩
  · exact ⟨pkt28 0⟩
  · exact ⟨pkt0 120⟩
  · exact ⟨pkt4 18⟩
  · exact ⟨pkt16 2⟩
  · exact ⟨pkt27 7⟩
  · exact ⟨pkt0 139⟩
  · exact ⟨pkt4 15⟩
  · exact ⟨pkt16 7⟩
  · exact ⟨pkt29 8⟩
  · exact ⟨pkt0 140⟩
  · exact ⟨pkt4 7⟩
  · exact ⟨pkt17 2⟩
  · exact ⟨pkt28 3⟩
  · exact ⟨pkt0 157⟩
  · exact ⟨pkt4 11⟩
  · exact ⟨pkt17 7⟩
  · exact ⟨pkt29 14⟩
  · exact ⟨pkt0 121⟩
  · exact ⟨pkt5 0⟩
  · exact ⟨pkt14 2⟩
  · exact ⟨pkt27 8⟩
  · exact ⟨pkt0 138⟩
  · exact ⟨pkt5 2⟩
  · exact ⟨pkt16 0⟩
  · exact ⟨pkt27 14⟩
  · exact ⟨pkt0 156⟩
  · exact ⟨pkt5 6⟩
  · exact ⟨pkt16 3⟩
  · exact ⟨pkt29 3⟩
  · exact ⟨pkt0 174⟩
  · exact ⟨pkt5 10⟩
  · exact ⟨pkt18 0⟩
  · exact ⟨pkt29 0⟩
  · exact ⟨pkt0 190⟩
  · exact ⟨pkt5 14⟩
  · exact ⟨pkt18 3⟩
  · exact ⟨pkt30 0⟩
  · exact ⟨pkt0 203⟩
  · exact ⟨pkt5 18⟩
  · exact ⟨pkt19 0⟩
  · exact ⟨pkt30 3⟩
  · exact ⟨pkt0 158⟩
  · exact ⟨pkt6 0⟩
  · exact ⟨pkt17 0⟩
  · exact ⟨pkt28 8⟩
  · exact ⟨pkt0 175⟩
  · exact ⟨pkt6 3⟩
  · exact ⟨pkt17 3⟩
  · exact ⟨pkt29 7⟩
  · exact ⟨pkt0 189⟩
  · exact ⟨pkt6 7⟩
  · exact ⟨pkt18 2⟩
  · exact ⟨pkt29 2⟩
  · exact ⟨pkt0 202⟩
  · exact ⟨pkt6 11⟩
  · exact ⟨pkt18 7⟩
  · exact ⟨pkt30 2⟩
  · exact ⟨pkt0 214⟩
  · exact ⟨pkt6 15⟩
  · exact ⟨pkt20 3⟩
  · exact ⟨pkt30 7⟩
  · exact ⟨pkt0 227⟩
  · exact ⟨pkt6 19⟩
  · exact ⟨pkt20 0⟩
  · exact ⟨pkt31 0⟩
  · exact ⟨pkt0 215⟩
  · exact ⟨pkt7 15⟩
  · exact ⟨pkt19 2⟩
  · exact ⟨pkt30 8⟩
  · exact ⟨pkt0 226⟩
  · exact ⟨pkt7 11⟩
  · exact ⟨pkt20 7⟩
  · exact ⟨pkt30 14⟩
  · exact ⟨pkt0 238⟩
  · exact ⟨pkt7 7⟩
  · exact ⟨pkt20 2⟩
  · exact ⟨pkt31 2⟩
  · exact ⟨pkt0 247⟩
  · exact ⟨pkt7 3⟩
  · exact ⟨pkt21 0⟩
  · exact ⟨pkt31 7⟩
  · exact ⟨pkt0 254⟩
  · exact ⟨pkt7 0⟩
  · exact ⟨pkt21 3⟩
  · exact ⟨pkt32 0⟩
end
end SquareHex.MixedMoves.E01PhysicalPackets00
#print axioms SquareHex.MixedMoves.E01PhysicalPackets00.charts
