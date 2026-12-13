import MixedFan40T03
import MixedTemplateSeparation
import MixedCertificateBlocks

namespace SquareHex.MixedMoves.MixedFan40T03Sep
open Template MixedFan40T03
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

private def w0 : Col := ![(1,0),(-1,0),(1,0),(1,0)]
private def w1 : Col := ![(0,0),(0,0),(1,0),(-1,0)]
private def w2 : Col := ![(0,0),(0,0),(0,0),(1,0)]
private def w3 : Col := ![(0,0),(0,0),(1,0),(0,0)]
private def w4 : Col := ![(0,0),(0,0),(6,0),(3,1)]
private def w5 : Col := ![(0,0),(0,0),(2,0),(-3,1)]
private def w6 : Col := ![(0,0),(0,0),(14,0),(21,5)]
private def w7 : Col := ![(0,0),(0,0),(30,0),(9,1)]
private def w8 : Col := ![(0,0),(0,0),(2,0),(-1,-1)]
private def w9 : Col := ![(0,0),(0,0),(6,0),(-7,1)]
private def v0 : Col := ![(20,0),(0,0),(0,0),(0,0)]
private def v1 : Col := ![(20,0),(20,0),(0,0),(0,0)]
private def v2 : Col := ![(0,0),(20,0),(20,0),(0,0)]
private def v3 : Col := ![(-20,0),(20,0),(20,0),(20,0)]
private def v4 : Col := ![(0,0),(20,0),(0,0),(0,0)]
private def v5 : Col := ![(0,0),(20,0),(0,0),(20,0)]
private def v6 : Col := ![(24,4),(26,6),(26,6),(-24,-4)]
private def v7 : Col := ![(24,4),(26,6),(-24,-4),(26,6)]
private def v8 : Col := ![(22,2),(13,3),(3,3),(-12,-2)]
private def v9 : Col := ![(42,2),(23,3),(-12,-2),(-7,3)]
private def v10 : Col := ![(52,12),(38,8),(13,3),(-27,-7)]
private def v11 : Col := ![(50,10),(35,5),(-5,-5),(-10,0)]
private def v12 : Col := ![(28,8),(32,2),(7,-3),(-3,-3)]
private def wallRow (t : Fin 10) : Col := (if t.val<5 then (if t.val<2 then (if t.val<1 then w0 else w1) else (if t.val<3 then w2 else (if t.val<4 then w3 else w4))) else (if t.val<7 then (if t.val<6 then w5 else w6) else (if t.val<8 then w7 else (if t.val<9 then w8 else w9))))
private def cornersOf (t : Fin 20) : I4 → Col := (if t.val<10 then (if t.val<5 then (if t.val<2 then (if t.val<1 then ![v0,v1,v2,v3] else ![v4,v1,v2,v3]) else (if t.val<3 then ![v0,v1,v5,v3] else (if t.val<4 then ![v0,v1,v2,v6] else ![v4,v1,v5,v3]))) else (if t.val<7 then (if t.val<6 then ![v4,v1,v2,v6] else ![v0,v1,v5,v7]) else (if t.val<8 then ![v0,v1,v8,v6] else (if t.val<9 then ![v4,v1,v5,v7] else ![v4,v1,v8,v6])))) else (if t.val<15 then (if t.val<12 then (if t.val<11 then ![v0,v1,v9,v7] else ![v0,v1,v8,v10]) else (if t.val<13 then ![v4,v1,v9,v7] else (if t.val<14 then ![v4,v1,v8,v10] else ![v0,v1,v9,v11]))) else (if t.val<17 then (if t.val<16 then ![v0,v1,v12,v10] else ![v4,v1,v9,v11]) else (if t.val<18 then ![v4,v1,v12,v10] else (if t.val<19 then ![v0,v1,v12,v11] else ![v4,v1,v12,v11])))))
private def plus (t : Fin 20) : ℕ := (if t.val<10 then (if t.val<5 then (if t.val<2 then (if t.val<1 then 7 else 6) else (if t.val<3 then 13 else (if t.val<4 then 19 else 12))) else (if t.val<7 then (if t.val<6 then 18 else 37) else (if t.val<8 then 35 else (if t.val<9 then 36 else 34)))) else (if t.val<15 then (if t.val<12 then (if t.val<11 then 69 else 131) else (if t.val<13 then 68 else (if t.val<14 then 130 else 1))) else (if t.val<17 then (if t.val<16 then 515 else 0) else (if t.val<18 then 514 else (if t.val<19 then 257 else 256)))))
private def minus (t : Fin 20) : ℕ := (if t.val<10 then (if t.val<5 then (if t.val<2 then (if t.val<1 then 0 else 1) else (if t.val<3 then 2 else (if t.val<4 then 4 else 3))) else (if t.val<7 then (if t.val<6 then 5 else 10) else (if t.val<8 then 20 else (if t.val<9 then 11 else 21)))) else (if t.val<15 then (if t.val<12 then (if t.val<11 then 42 else 52) else (if t.val<13 then 43 else (if t.val<14 then 53 else 362))) else (if t.val<17 then (if t.val<16 then 180 else 363) else (if t.val<18 then 181 else (if t.val<19 then 692 else 693)))))
def bank : Bank (Fin 20) 10 := ⟨wallRow,cornersOf,plus,minus⟩

private abbrev signs (t : Fin 20) := ∀ w : Fin 10, ((bank.plus t).testBit w.val → ∀ j,nonnegative false (zdot false (bank.row w) (bank.point t j))) ∧ ((bank.minus t).testBit w.val → ∀ j,nonnegative false (zscale (-1) (zdot false (bank.row w) (bank.point t j))))
private theorem signsB0 : block signs 0 := by decide
private theorem signsB1 : block signs 1 := by decide
private theorem signsB2 : block signs 2 := by decide
private theorem signsB3 : block signs 3 := by decide
private theorem signsB4 : block signs 4 := by decide
private theorem signsAll : ∀ t,signs t := by
  refine from_blocks (k:=5) signs (by decide) ?_
  intro i; fin_cases i
  · exact signsB0
  · exact signsB1
  · exact signsB2
  · exact signsB3
  · exact signsB4

private abbrev masks (t : Fin 20) := ∀ u : Fin 20, t≠u → bank.overlap t u
private theorem masksB0 : block masks 0 := by decide
private theorem masksB1 : block masks 1 := by decide
private theorem masksB2 : block masks 2 := by decide
private theorem masksB3 : block masks 3 := by decide
private theorem masksB4 : block masks 4 := by decide
private theorem masksAll : ∀ t,masks t := by
  refine from_blocks (k:=5) masks (by decide) ?_
  intro i; fin_cases i
  · exact masksB0
  · exact masksB1
  · exact masksB2
  · exact masksB3
  · exact masksB4

private abbrev coordinates (t : Fin 20) := ∀ j i,bank.point t j i=cornerNum atlas t j i
private theorem coordinatesB0 : block coordinates 0 := by decide
private theorem coordinatesB1 : block coordinates 1 := by decide
private theorem coordinatesB2 : block coordinates 2 := by decide
private theorem coordinatesB3 : block coordinates 3 := by decide
private theorem coordinatesB4 : block coordinates 4 := by decide
private theorem coordinatesAll : ∀ t,coordinates t := by
  refine from_blocks (k:=5) coordinates (by decide) ?_
  intro i; fin_cases i
  · exact coordinatesB0
  · exact coordinatesB1
  · exact coordinatesB2
  · exact coordinatesB3
  · exact coordinatesB4

theorem separated : Separated false atlas bank where
  points := coordinatesAll
  proper := by decide
  width := by decide
  sides := signsAll
  cover := masksAll

theorem interiors {t u : Fin 20} (ne : t≠u) :
    Disjoint (interior (Panels.cone (developedRay checked t)))
      (interior (Panels.cone (developedRay checked u))) := interior_disjoint checked separated ne

end
end SquareHex.MixedMoves.MixedFan40T03Sep
#print axioms SquareHex.MixedMoves.MixedFan40T03Sep.interiors
