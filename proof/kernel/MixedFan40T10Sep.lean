import MixedFan40T10
import MixedTemplateSeparation
import MixedCertificateBlocks

namespace SquareHex.MixedMoves.MixedFan40T10Sep
open Template MixedFan40T10
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

private def w0 : Col := ![(1,0),(-1,0),(2,0),(1,0)]
private def w1 : Col := ![(0,0),(1,0),(-1,0),(0,0)]
private def w2 : Col := ![(0,0),(0,0),(1,0),(-2,0)]
private def w3 : Col := ![(1,0),(0,0),(1,0),(1,0)]
private def w4 : Col := ![(1,0),(2,0),(-1,0),(1,0)]
private def w5 : Col := ![(0,0),(1,0),(0,0),(-2,0)]
private def w6 : Col := ![(0,0),(2,0),(-1,0),(-2,0)]
private def w7 : Col := ![(2,0),(1,0),(1,0),(2,0)]
private def w8 : Col := ![(1,0),(0,0),(2,0),(-1,0)]
private def w9 : Col := ![(2,0),(0,0),(3,0),(0,0)]
private def w10 : Col := ![(1,0),(1,0),(0,0),(1,0)]
private def w11 : Col := ![(0,0),(1,0),(-2,0),(2,0)]
private def w12 : Col := ![(1,0),(1,0),(1,0),(-1,0)]
private def w13 : Col := ![(1,0),(0,0),(0,0),(3,0)]
private def w14 : Col := ![(1,0),(2,0),(0,0),(-1,0)]
private def w15 : Col := ![(2,0),(3,0),(0,0),(0,0)]
private def w16 : Col := ![(2,0),(1,0),(2,0),(0,0)]
private def w17 : Col := ![(3,0),(2,0),(2,0),(1,0)]
private def w18 : Col := ![(2,0),(2,0),(1,0),(0,0)]
private def v0 : Col := ![(1,0),(0,0),(0,0),(0,0)]
private def v1 : Col := ![(1,0),(1,0),(0,0),(0,0)]
private def v2 : Col := ![(-1,0),(1,0),(1,0),(0,0)]
private def v3 : Col := ![(-3,0),(2,0),(2,0),(1,0)]
private def v4 : Col := ![(0,0),(1,0),(0,0),(0,0)]
private def v5 : Col := ![(1,0),(0,0),(1,0),(0,0)]
private def v6 : Col := ![(0,0),(1,0),(0,0),(1,0)]
private def v7 : Col := ![(-2,0),(3,0),(1,0),(0,0)]
private def v8 : Col := ![(0,0),(0,0),(1,0),(0,0)]
private def v9 : Col := ![(0,0),(0,0),(1,0),(1,0)]
private def v10 : Col := ![(1,0),(0,0),(0,0),(1,0)]
private def v11 : Col := ![(-2,0),(2,0),(1,0),(0,0)]
private def v12 : Col := ![(-3,0),(3,0),(1,0),(1,0)]
private def v13 : Col := ![(-1,0),(2,0),(0,0),(1,0)]
private def v14 : Col := ![(-2,0),(1,0),(3,0),(0,0)]
private def v15 : Col := ![(0,0),(0,0),(0,0),(1,0)]
private def v16 : Col := ![(-5,0),(4,0),(3,0),(0,0)]
private def v17 : Col := ![(-1,0),(1,0),(0,0),(1,0)]
private def v18 : Col := ![(-2,0),(1,0),(2,0),(0,0)]
private def v19 : Col := ![(-3,0),(1,0),(3,0),(1,0)]
private def v20 : Col := ![(-1,0),(0,0),(2,0),(1,0)]
private def v21 : Col := ![(-1,0),(1,0),(0,0),(2,0)]
private def v22 : Col := ![(-3,0),(2,0),(2,0),(0,0)]
private def v23 : Col := ![(-6,0),(4,0),(3,0),(1,0)]
private def v24 : Col := ![(-5,0),(4,0),(2,0),(1,0)]
private def v25 : Col := ![(-5,0),(3,0),(4,0),(0,0)]
private def v26 : Col := ![(-1,0),(0,0),(1,0),(1,0)]
private def v27 : Col := ![(-1,0),(0,0),(1,0),(2,0)]
private def v28 : Col := ![(-2,0),(1,0),(1,0),(1,0)]
private def v29 : Col := ![(-3,0),(2,0),(1,0),(1,0)]
private def v30 : Col := ![(-4,0),(3,0),(1,0),(2,0)]
private def v31 : Col := ![(-6,0),(3,0),(4,0),(1,0)]
private def v32 : Col := ![(-5,0),(2,0),(4,0),(1,0)]
private def v33 : Col := ![(-7,0),(4,0),(4,0),(1,0)]
private def v34 : Col := ![(-3,0),(1,0),(2,0),(1,0)]
private def v35 : Col := ![(-4,0),(1,0),(3,0),(2,0)]
private def v36 : Col := ![(-4,0),(2,0),(2,0),(1,0)]
private def v37 : Col := ![(-7,0),(4,0),(3,0),(2,0)]
private def v38 : Col := ![(-7,0),(3,0),(4,0),(2,0)]
private def wallRow (t : Fin 19) : Col := (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then w0 else w1) else (if t.val<3 then w2 else w3)) else (if t.val<6 then (if t.val<5 then w4 else w5) else (if t.val<7 then w6 else (if t.val<8 then w7 else w8)))) else (if t.val<14 then (if t.val<11 then (if t.val<10 then w9 else w10) else (if t.val<12 then w11 else (if t.val<13 then w12 else w13))) else (if t.val<16 then (if t.val<15 then w14 else w15) else (if t.val<17 then w16 else (if t.val<18 then w17 else w18)))))
private def cornersOf (t : Fin 72) : I4 → Col := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then ![v0,v1,v2,v3] else ![v4,v1,v2,v3]) else (if t.val<3 then ![v0,v5,v2,v3] else ![v0,v1,v6,v3])) else (if t.val<6 then (if t.val<5 then ![v4,v7,v2,v3] else ![v4,v1,v6,v3]) else (if t.val<7 then ![v8,v5,v2,v3] else (if t.val<8 then ![v0,v5,v9,v3] else ![v0,v10,v6,v3])))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then ![v11,v7,v2,v3] else ![v4,v7,v12,v3]) else (if t.val<12 then ![v4,v13,v6,v3] else ![v8,v14,v2,v3])) else (if t.val<15 then (if t.val<14 then ![v8,v5,v9,v3] else ![v0,v10,v9,v3]) else (if t.val<16 then ![v15,v10,v6,v3] else (if t.val<17 then ![v11,v16,v2,v3] else ![v11,v7,v12,v3]))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then ![v4,v13,v12,v3] else ![v17,v13,v6,v3]) else (if t.val<21 then ![v18,v14,v2,v3] else ![v8,v14,v19,v3])) else (if t.val<24 then (if t.val<23 then ![v8,v20,v9,v3] else ![v15,v10,v9,v3]) else (if t.val<25 then ![v15,v21,v6,v3] else (if t.val<26 then ![v22,v16,v2,v3] else ![v11,v16,v23,v3])))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then ![v11,v24,v12,v3] else ![v17,v13,v12,v3]) else (if t.val<30 then ![v17,v21,v6,v3] else ![v18,v25,v2,v3])) else (if t.val<33 then (if t.val<32 then ![v18,v14,v19,v3] else ![v8,v20,v19,v3]) else (if t.val<34 then ![v26,v20,v9,v3] else (if t.val<35 then ![v15,v27,v9,v3] else ![v15,v21,v28,v3])))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then ![v22,v25,v2,v3] else ![v22,v16,v23,v3]) else (if t.val<39 then ![v11,v24,v23,v3] else ![v29,v24,v12,v3])) else (if t.val<42 then (if t.val<41 then ![v17,v30,v12,v3] else ![v17,v21,v28,v3]) else (if t.val<43 then ![v18,v25,v31,v3] else (if t.val<44 then ![v18,v32,v19,v3] else ![v26,v20,v19,v3])))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then ![v26,v27,v9,v3] else ![v15,v27,v28,v3]) else (if t.val<48 then ![v22,v25,v31,v3] else ![v22,v33,v23,v3])) else (if t.val<51 then (if t.val<50 then ![v29,v24,v23,v3] else ![v29,v30,v12,v3]) else (if t.val<52 then ![v17,v30,v28,v3] else (if t.val<53 then ![v18,v32,v31,v3] else ![v34,v32,v19,v3]))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then ![v26,v35,v19,v3] else ![v26,v27,v28,v3]) else (if t.val<57 then ![v22,v33,v31,v3] else ![v36,v33,v23,v3])) else (if t.val<60 then (if t.val<59 then ![v29,v37,v23,v3] else ![v29,v30,v28,v3]) else (if t.val<61 then ![v34,v32,v31,v3] else (if t.val<62 then ![v34,v35,v19,v3] else ![v26,v35,v28,v3])))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then ![v36,v33,v31,v3] else ![v36,v37,v23,v3]) else (if t.val<66 then ![v29,v37,v28,v3] else ![v34,v38,v31,v3])) else (if t.val<69 then (if t.val<68 then ![v34,v35,v28,v3] else ![v36,v38,v31,v3]) else (if t.val<70 then ![v36,v37,v28,v3] else (if t.val<71 then ![v34,v38,v28,v3] else ![v36,v38,v28,v3])))))))
private def plus (t : Fin 72) : ℕ := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 7 else 14) else (if t.val<3 then 57 else 67)) else (if t.val<6 then (if t.val<5 then 406 else 586) else (if t.val<7 then 1193 else (if t.val<8 then 25 else 4611)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 1302 else 4274) else (if t.val<12 then 4170 else 16553)) else (if t.val<15 then (if t.val<14 then 38025 else 6169) else (if t.val<16 then 515 else (if t.val<17 then 65814 else 136210))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 12466 else 74) else (if t.val<21 then 16425 else 4489)) else (if t.val<24 then (if t.val<23 then 5257 else 34841) else (if t.val<25 then 262147 else (if t.val<26 then 102406 else 22)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 5138 else 147602) else (if t.val<30 then 262154 else 262213)) else (if t.val<33 then (if t.val<32 then 135433 else 12681) else (if t.val<34 then 1161 else (if t.val<35 then 67609 else 3)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 262724 else 36870) else (if t.val<39 then 6166 else 1042)) else (if t.val<42 then (if t.val<41 then 16530 else 10) else (if t.val<43 then 69 else (if t.val<44 then 4361 else 131465)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 68745 else 2073) else (if t.val<48 then 580 else 4102)) else (if t.val<51 then (if t.val<50 then 34866 else 25618) else (if t.val<52 then 146 else (if t.val<53 then 4613 else 265))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 393 else 3209) else (if t.val<57 then 4164 else 6)) else (if t.val<60 then (if t.val<59 then 2098 else 9234) else (if t.val<61 then 517 else (if t.val<62 then 8457 else 137)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 68 else 2082) else (if t.val<66 then 18 else 5)) else (if t.val<69 then (if t.val<68 then 9 else 4) else (if t.val<70 then 2 else (if t.val<71 then 1 else 0)))))))
private def minus (t : Fin 72) : ℕ := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 0 else 1) else (if t.val<3 then 2 else 4)) else (if t.val<6 then (if t.val<5 then 9 else 5) else (if t.val<7 then 18 else (if t.val<8 then 2082 else 68)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 137 else 8457) else (if t.val<12 then 517 else 1042)) else (if t.val<15 then (if t.val<14 then 2098 else 34) else (if t.val<16 then 4164 else (if t.val<17 then 1161 else 393))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 13 else 4613) else (if t.val<21 then 146 else 25618)) else (if t.val<24 then (if t.val<23 then 34866 else 4130) else (if t.val<25 then 580 else (if t.val<26 then 2073 else 68745)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 131465 else 4109) else (if t.val<30 then 69 else 10)) else (if t.val<33 then (if t.val<32 then 16530 else 1074) else (if t.val<34 then 6194 else (if t.val<35 then 36898 else 262724)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 3 else 67609) else (if t.val<39 then 1417 else 12429)) else (if t.val<42 then (if t.val<41 then 135181 else 262213) else (if t.val<43 then 262154 else (if t.val<44 then 147602 else 5170)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 50 else 102434) else (if t.val<48 then 262147 else 34841)) else (if t.val<51 then (if t.val<50 then 5513 else 4237) else (if t.val<52 then 20493 else (if t.val<53 then 74 else 12466))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 136242 else 65586) else (if t.val<57 then 515 else 6169)) else (if t.val<60 then (if t.val<59 then 38281 else 20621) else (if t.val<61 then 4170 else (if t.val<62 then 4274 else 1330)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 4611 else 25) else (if t.val<66 then 1197 else 586)) else (if t.val<69 then (if t.val<68 then 434 else 67) else (if t.val<70 then 61 else (if t.val<71 then 14 else 7)))))))
def bank : Bank (Fin 72) 19 := ⟨wallRow,cornersOf,plus,minus⟩

private abbrev signs (t : Fin 72) := ∀ w : Fin 19, ((bank.plus t).testBit w.val → ∀ j,nonnegative false (zdot false (bank.row w) (bank.point t j))) ∧ ((bank.minus t).testBit w.val → ∀ j,nonnegative false (zscale (-1) (zdot false (bank.row w) (bank.point t j))))
private theorem signsB0 : block signs 0 := by decide
private theorem signsB1 : block signs 1 := by decide
private theorem signsB2 : block signs 2 := by decide
private theorem signsB3 : block signs 3 := by decide
private theorem signsB4 : block signs 4 := by decide
private theorem signsB5 : block signs 5 := by decide
private theorem signsB6 : block signs 6 := by decide
private theorem signsB7 : block signs 7 := by decide
private theorem signsB8 : block signs 8 := by decide
private theorem signsB9 : block signs 9 := by decide
private theorem signsB10 : block signs 10 := by decide
private theorem signsB11 : block signs 11 := by decide
private theorem signsB12 : block signs 12 := by decide
private theorem signsB13 : block signs 13 := by decide
private theorem signsB14 : block signs 14 := by decide
private theorem signsB15 : block signs 15 := by decide
private theorem signsB16 : block signs 16 := by decide
private theorem signsB17 : block signs 17 := by decide
private theorem signsAll : ∀ t,signs t := by
  refine from_blocks (k:=18) signs (by decide) ?_
  intro i; fin_cases i
  · exact signsB0
  · exact signsB1
  · exact signsB2
  · exact signsB3
  · exact signsB4
  · exact signsB5
  · exact signsB6
  · exact signsB7
  · exact signsB8
  · exact signsB9
  · exact signsB10
  · exact signsB11
  · exact signsB12
  · exact signsB13
  · exact signsB14
  · exact signsB15
  · exact signsB16
  · exact signsB17

private abbrev masks (t : Fin 72) := ∀ u : Fin 72, t≠u → bank.overlap t u
private theorem masksB0 : block masks 0 := by decide
private theorem masksB1 : block masks 1 := by decide
private theorem masksB2 : block masks 2 := by decide
private theorem masksB3 : block masks 3 := by decide
private theorem masksB4 : block masks 4 := by decide
private theorem masksB5 : block masks 5 := by decide
private theorem masksB6 : block masks 6 := by decide
private theorem masksB7 : block masks 7 := by decide
private theorem masksB8 : block masks 8 := by decide
private theorem masksB9 : block masks 9 := by decide
private theorem masksB10 : block masks 10 := by decide
private theorem masksB11 : block masks 11 := by decide
private theorem masksB12 : block masks 12 := by decide
private theorem masksB13 : block masks 13 := by decide
private theorem masksB14 : block masks 14 := by decide
private theorem masksB15 : block masks 15 := by decide
private theorem masksB16 : block masks 16 := by decide
private theorem masksB17 : block masks 17 := by decide
private theorem masksAll : ∀ t,masks t := by
  refine from_blocks (k:=18) masks (by decide) ?_
  intro i; fin_cases i
  · exact masksB0
  · exact masksB1
  · exact masksB2
  · exact masksB3
  · exact masksB4
  · exact masksB5
  · exact masksB6
  · exact masksB7
  · exact masksB8
  · exact masksB9
  · exact masksB10
  · exact masksB11
  · exact masksB12
  · exact masksB13
  · exact masksB14
  · exact masksB15
  · exact masksB16
  · exact masksB17

private abbrev coordinates (t : Fin 72) := ∀ j i,bank.point t j i=cornerNum atlas t j i
private theorem coordinatesB0 : block coordinates 0 := by decide
private theorem coordinatesB1 : block coordinates 1 := by decide
private theorem coordinatesB2 : block coordinates 2 := by decide
private theorem coordinatesB3 : block coordinates 3 := by decide
private theorem coordinatesB4 : block coordinates 4 := by decide
private theorem coordinatesB5 : block coordinates 5 := by decide
private theorem coordinatesB6 : block coordinates 6 := by decide
private theorem coordinatesB7 : block coordinates 7 := by decide
private theorem coordinatesB8 : block coordinates 8 := by decide
private theorem coordinatesB9 : block coordinates 9 := by decide
private theorem coordinatesB10 : block coordinates 10 := by decide
private theorem coordinatesB11 : block coordinates 11 := by decide
private theorem coordinatesB12 : block coordinates 12 := by decide
private theorem coordinatesB13 : block coordinates 13 := by decide
private theorem coordinatesB14 : block coordinates 14 := by decide
private theorem coordinatesB15 : block coordinates 15 := by decide
private theorem coordinatesB16 : block coordinates 16 := by decide
private theorem coordinatesB17 : block coordinates 17 := by decide
private theorem coordinatesAll : ∀ t,coordinates t := by
  refine from_blocks (k:=18) coordinates (by decide) ?_
  intro i; fin_cases i
  · exact coordinatesB0
  · exact coordinatesB1
  · exact coordinatesB2
  · exact coordinatesB3
  · exact coordinatesB4
  · exact coordinatesB5
  · exact coordinatesB6
  · exact coordinatesB7
  · exact coordinatesB8
  · exact coordinatesB9
  · exact coordinatesB10
  · exact coordinatesB11
  · exact coordinatesB12
  · exact coordinatesB13
  · exact coordinatesB14
  · exact coordinatesB15
  · exact coordinatesB16
  · exact coordinatesB17

theorem separated : Separated false atlas bank where
  points := coordinatesAll
  proper := by decide
  width := by decide
  sides := signsAll
  cover := masksAll

theorem interiors {t u : Fin 72} (ne : t≠u) :
    Disjoint (interior (Panels.cone (developedRay checked t)))
      (interior (Panels.cone (developedRay checked u))) := interior_disjoint checked separated ne

end
end SquareHex.MixedMoves.MixedFan40T10Sep
#print axioms SquareHex.MixedMoves.MixedFan40T10Sep.interiors
