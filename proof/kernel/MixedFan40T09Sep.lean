import MixedFan40T09
import MixedTemplateSeparation
import MixedCertificateBlocks

namespace SquareHex.MixedMoves.MixedFan40T09Sep
open Template MixedFan40T09
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

private def w0 : Col := ![(1,0),(-1,0),(1,0),(1,0)]
private def w1 : Col := ![(0,0),(1,0),(-1,0),(0,0)]
private def w2 : Col := ![(0,0),(0,0),(1,0),(-1,0)]
private def w3 : Col := ![(1,0),(0,0),(0,0),(1,0)]
private def w4 : Col := ![(1,0),(1,0),(-1,0),(1,0)]
private def w5 : Col := ![(0,0),(1,0),(0,0),(-1,0)]
private def w6 : Col := ![(1,0),(0,0),(1,0),(0,0)]
private def w7 : Col := ![(1,0),(1,0),(1,0),(-1,0)]
private def w8 : Col := ![(1,0),(1,0),(0,0),(0,0)]
private def v0 : Col := ![(1,0),(0,0),(0,0),(0,0)]
private def v1 : Col := ![(1,0),(1,0),(0,0),(0,0)]
private def v2 : Col := ![(0,0),(1,0),(1,0),(0,0)]
private def v3 : Col := ![(-1,0),(1,0),(1,0),(1,0)]
private def v4 : Col := ![(0,0),(1,0),(0,0),(0,0)]
private def v5 : Col := ![(1,0),(0,0),(1,0),(0,0)]
private def v6 : Col := ![(0,0),(1,0),(0,0),(1,0)]
private def v7 : Col := ![(-1,0),(2,0),(1,0),(0,0)]
private def v8 : Col := ![(0,0),(0,0),(1,0),(0,0)]
private def v9 : Col := ![(0,0),(0,0),(1,0),(1,0)]
private def v10 : Col := ![(1,0),(0,0),(0,0),(1,0)]
private def v11 : Col := ![(-1,0),(1,0),(1,0),(0,0)]
private def v12 : Col := ![(-2,0),(2,0),(1,0),(1,0)]
private def v13 : Col := ![(-1,0),(2,0),(0,0),(1,0)]
private def v14 : Col := ![(-1,0),(1,0),(2,0),(0,0)]
private def v15 : Col := ![(0,0),(0,0),(0,0),(1,0)]
private def v16 : Col := ![(-1,0),(1,0),(0,0),(1,0)]
private def v17 : Col := ![(-2,0),(1,0),(2,0),(1,0)]
private def v18 : Col := ![(-1,0),(0,0),(2,0),(1,0)]
private def v19 : Col := ![(-1,0),(1,0),(0,0),(2,0)]
private def v20 : Col := ![(-3,0),(2,0),(2,0),(1,0)]
private def v21 : Col := ![(-1,0),(0,0),(1,0),(1,0)]
private def v22 : Col := ![(-1,0),(0,0),(1,0),(2,0)]
private def v23 : Col := ![(-2,0),(1,0),(1,0),(2,0)]
private def v24 : Col := ![(-2,0),(1,0),(1,0),(1,0)]
private def v25 : Col := ![(-3,0),(2,0),(1,0),(2,0)]
private def v26 : Col := ![(-3,0),(1,0),(2,0),(2,0)]
private def wallRow (t : Fin 9) : Col := (if t.val<4 then (if t.val<2 then (if t.val<1 then w0 else w1) else (if t.val<3 then w2 else w3)) else (if t.val<6 then (if t.val<5 then w4 else w5) else (if t.val<7 then w6 else (if t.val<8 then w7 else w8))))
private def cornersOf (t : Fin 48) : I4 → Col := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then ![v0,v1,v2,v3] else (if t.val<2 then ![v4,v1,v2,v3] else ![v0,v5,v2,v3])) else (if t.val<4 then ![v0,v1,v6,v3] else (if t.val<5 then ![v4,v7,v2,v3] else ![v4,v1,v6,v3]))) else (if t.val<9 then (if t.val<7 then ![v8,v5,v2,v3] else (if t.val<8 then ![v0,v5,v9,v3] else ![v0,v10,v6,v3])) else (if t.val<10 then ![v11,v7,v2,v3] else (if t.val<11 then ![v4,v7,v12,v3] else ![v4,v13,v6,v3])))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then ![v8,v14,v2,v3] else (if t.val<14 then ![v8,v5,v9,v3] else ![v0,v10,v9,v3])) else (if t.val<16 then ![v15,v10,v6,v3] else (if t.val<17 then ![v11,v14,v2,v3] else ![v11,v7,v12,v3]))) else (if t.val<21 then (if t.val<19 then ![v4,v13,v12,v3] else (if t.val<20 then ![v16,v13,v6,v3] else ![v8,v14,v17,v3])) else (if t.val<22 then ![v8,v18,v9,v3] else (if t.val<23 then ![v15,v10,v9,v3] else ![v15,v19,v6,v3]))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then ![v11,v14,v17,v3] else (if t.val<26 then ![v11,v20,v12,v3] else ![v16,v13,v12,v3])) else (if t.val<28 then ![v16,v19,v6,v3] else (if t.val<29 then ![v8,v18,v17,v3] else ![v21,v18,v9,v3]))) else (if t.val<33 then (if t.val<31 then ![v15,v22,v9,v3] else (if t.val<32 then ![v15,v19,v23,v3] else ![v11,v20,v17,v3])) else (if t.val<34 then ![v24,v20,v12,v3] else (if t.val<35 then ![v16,v25,v12,v3] else ![v16,v19,v23,v3])))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then ![v21,v18,v17,v3] else (if t.val<38 then ![v21,v22,v9,v3] else ![v15,v22,v23,v3])) else (if t.val<40 then ![v24,v20,v17,v3] else (if t.val<41 then ![v24,v25,v12,v3] else ![v16,v25,v23,v3]))) else (if t.val<45 then (if t.val<43 then ![v21,v26,v17,v3] else (if t.val<44 then ![v21,v22,v23,v3] else ![v24,v26,v17,v3])) else (if t.val<46 then ![v24,v25,v23,v3] else (if t.val<47 then ![v21,v26,v23,v3] else ![v24,v26,v23,v3]))))))
private def plus (t : Fin 48) : ℕ := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 7 else (if t.val<2 then 14 else 61)) else (if t.val<4 then 35 else (if t.val<5 then 86 else 106))) else (if t.val<9 then (if t.val<7 then 45 else (if t.val<8 then 29 else 195)) else (if t.val<10 then 70 else (if t.val<11 then 22 else 170)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 293 else (if t.val<14 then 397 else 217)) else (if t.val<16 then 67 else (if t.val<17 then 356 else 390))) else (if t.val<21 then (if t.val<19 then 178 else (if t.val<20 then 42 else 37)) else (if t.val<22 then 141 else (if t.val<23 then 345 else 259))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 100 else (if t.val<26 then 134 else 306)) else (if t.val<28 then 266 else (if t.val<29 then 197 else 13))) else (if t.val<33 then (if t.val<31 then 89 else (if t.val<32 then 3 else 164)) else (if t.val<34 then 6 else (if t.val<35 then 50 else 10)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 69 else (if t.val<38 then 73 else 25)) else (if t.val<40 then 36 else (if t.val<41 then 34 else 18))) else (if t.val<45 then (if t.val<43 then 5 else (if t.val<44 then 9 else 4)) else (if t.val<46 then 2 else (if t.val<47 then 1 else 0))))))
private def minus (t : Fin 48) : ℕ := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 0 else (if t.val<2 then 1 else 2)) else (if t.val<4 then 4 else (if t.val<5 then 9 else 5))) else (if t.val<9 then (if t.val<7 then 18 else (if t.val<8 then 34 else 36)) else (if t.val<10 then 25 else (if t.val<11 then 73 else 69)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 10 else (if t.val<14 then 50 else 6)) else (if t.val<16 then 164 else (if t.val<17 then 3 else 89))) else (if t.val<21 then (if t.val<19 then 13 else (if t.val<20 then 197 else 266)) else (if t.val<22 then 306 else (if t.val<23 then 134 else 100))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 259 else (if t.val<26 then 345 else 141)) else (if t.val<28 then 37 else (if t.val<29 then 42 else 178))) else (if t.val<33 then (if t.val<31 then 390 else (if t.val<32 then 356 else 67)) else (if t.val<34 then 217 else (if t.val<35 then 397 else 293)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 170 else (if t.val<38 then 22 else 70)) else (if t.val<40 then 195 else (if t.val<41 then 29 else 45))) else (if t.val<45 then (if t.val<43 then 106 else (if t.val<44 then 86 else 35)) else (if t.val<46 then 61 else (if t.val<47 then 14 else 7))))))
def bank : Bank (Fin 48) 9 := ⟨wallRow,cornersOf,plus,minus⟩

private abbrev signs (t : Fin 48) := ∀ w : Fin 9, ((bank.plus t).testBit w.val → ∀ j,nonnegative false (zdot false (bank.row w) (bank.point t j))) ∧ ((bank.minus t).testBit w.val → ∀ j,nonnegative false (zscale (-1) (zdot false (bank.row w) (bank.point t j))))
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
private theorem signsAll : ∀ t,signs t := by
  refine from_blocks (k:=12) signs (by decide) ?_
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

private abbrev masks (t : Fin 48) := ∀ u : Fin 48, t≠u → bank.overlap t u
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
private theorem masksAll : ∀ t,masks t := by
  refine from_blocks (k:=12) masks (by decide) ?_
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

private abbrev coordinates (t : Fin 48) := ∀ j i,bank.point t j i=cornerNum atlas t j i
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
private theorem coordinatesAll : ∀ t,coordinates t := by
  refine from_blocks (k:=12) coordinates (by decide) ?_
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

theorem separated : Separated false atlas bank where
  points := coordinatesAll
  proper := by decide
  width := by decide
  sides := signsAll
  cover := masksAll

theorem interiors {t u : Fin 48} (ne : t≠u) :
    Disjoint (interior (Panels.cone (developedRay checked t)))
      (interior (Panels.cone (developedRay checked u))) := interior_disjoint checked separated ne

end
end SquareHex.MixedMoves.MixedFan40T09Sep
#print axioms SquareHex.MixedMoves.MixedFan40T09Sep.interiors
