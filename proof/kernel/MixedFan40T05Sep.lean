import MixedFan40T05
import MixedTemplateSeparation
import MixedCertificateBlocks

namespace SquareHex.MixedMoves.MixedFan40T05Sep
open Template MixedFan40T05
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

private def w0 : Col := ![(1,0),(-1,0),(1,0),(1,0)]
private def w1 : Col := ![(0,0),(1,0),(-1,0),(0,0)]
private def w2 : Col := ![(0,0),(0,0),(0,0),(1,0)]
private def w3 : Col := ![(1,0),(0,0),(0,0),(1,0)]
private def w4 : Col := ![(1,0),(1,0),(-1,0),(1,0)]
private def v0 : Col := ![(20,0),(0,0),(0,0),(0,0)]
private def v1 : Col := ![(20,0),(20,0),(0,0),(0,0)]
private def v2 : Col := ![(0,0),(20,0),(20,0),(0,0)]
private def v3 : Col := ![(-20,0),(20,0),(20,0),(20,0)]
private def v4 : Col := ![(0,0),(20,0),(0,0),(0,0)]
private def v5 : Col := ![(20,0),(0,0),(20,0),(0,0)]
private def v6 : Col := ![(24,4),(26,6),(26,6),(-24,-4)]
private def v7 : Col := ![(-20,0),(40,0),(20,0),(0,0)]
private def v8 : Col := ![(0,0),(0,0),(20,0),(0,0)]
private def v9 : Col := ![(-20,0),(20,0),(20,0),(0,0)]
private def v10 : Col := ![(-20,0),(20,0),(40,0),(0,0)]
private def wallRow (t : Fin 5) : Col := (if t.val<2 then (if t.val<1 then w0 else w1) else (if t.val<3 then w2 else (if t.val<4 then w3 else w4)))
private def cornersOf (t : Fin 16) : I4 → Col := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then ![v0,v1,v2,v3] else ![v4,v1,v2,v3]) else (if t.val<3 then ![v0,v5,v2,v3] else ![v0,v1,v2,v6])) else (if t.val<6 then (if t.val<5 then ![v4,v7,v2,v3] else ![v4,v1,v2,v6]) else (if t.val<7 then ![v8,v5,v2,v3] else ![v0,v5,v2,v6]))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then ![v9,v7,v2,v3] else ![v4,v7,v2,v6]) else (if t.val<11 then ![v8,v10,v2,v3] else ![v8,v5,v2,v6])) else (if t.val<14 then (if t.val<13 then ![v9,v10,v2,v3] else ![v9,v7,v2,v6]) else (if t.val<15 then ![v8,v10,v2,v6] else ![v9,v10,v2,v6]))))
private def plus (t : Fin 16) : ℕ := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 7 else 14) else (if t.val<3 then 29 else 3)) else (if t.val<6 then (if t.val<5 then 22 else 10) else (if t.val<7 then 13 else 25))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 6 else 18) else (if t.val<11 then 5 else 9)) else (if t.val<14 then (if t.val<13 then 4 else 2) else (if t.val<15 then 1 else 0))))
private def minus (t : Fin 16) : ℕ := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 0 else 1) else (if t.val<3 then 2 else 4)) else (if t.val<6 then (if t.val<5 then 9 else 5) else (if t.val<7 then 18 else 6))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 25 else 13) else (if t.val<11 then 10 else 22)) else (if t.val<14 then (if t.val<13 then 3 else 29) else (if t.val<15 then 14 else 7))))
def bank : Bank (Fin 16) 5 := ⟨wallRow,cornersOf,plus,minus⟩

private abbrev signs (t : Fin 16) := ∀ w : Fin 5, ((bank.plus t).testBit w.val → ∀ j,nonnegative false (zdot false (bank.row w) (bank.point t j))) ∧ ((bank.minus t).testBit w.val → ∀ j,nonnegative false (zscale (-1) (zdot false (bank.row w) (bank.point t j))))
private theorem signsB0 : block signs 0 := by decide
private theorem signsB1 : block signs 1 := by decide
private theorem signsB2 : block signs 2 := by decide
private theorem signsB3 : block signs 3 := by decide
private theorem signsAll : ∀ t,signs t := by
  refine from_blocks (k:=4) signs (by decide) ?_
  intro i; fin_cases i
  · exact signsB0
  · exact signsB1
  · exact signsB2
  · exact signsB3

private abbrev masks (t : Fin 16) := ∀ u : Fin 16, t≠u → bank.overlap t u
private theorem masksB0 : block masks 0 := by decide
private theorem masksB1 : block masks 1 := by decide
private theorem masksB2 : block masks 2 := by decide
private theorem masksB3 : block masks 3 := by decide
private theorem masksAll : ∀ t,masks t := by
  refine from_blocks (k:=4) masks (by decide) ?_
  intro i; fin_cases i
  · exact masksB0
  · exact masksB1
  · exact masksB2
  · exact masksB3

private abbrev coordinates (t : Fin 16) := ∀ j i,bank.point t j i=cornerNum atlas t j i
private theorem coordinatesB0 : block coordinates 0 := by decide
private theorem coordinatesB1 : block coordinates 1 := by decide
private theorem coordinatesB2 : block coordinates 2 := by decide
private theorem coordinatesB3 : block coordinates 3 := by decide
private theorem coordinatesAll : ∀ t,coordinates t := by
  refine from_blocks (k:=4) coordinates (by decide) ?_
  intro i; fin_cases i
  · exact coordinatesB0
  · exact coordinatesB1
  · exact coordinatesB2
  · exact coordinatesB3

theorem separated : Separated false atlas bank where
  points := coordinatesAll
  proper := by decide
  width := by decide
  sides := signsAll
  cover := masksAll

theorem interiors {t u : Fin 16} (ne : t≠u) :
    Disjoint (interior (Panels.cone (developedRay checked t)))
      (interior (Panels.cone (developedRay checked u))) := interior_disjoint checked separated ne

end
end SquareHex.MixedMoves.MixedFan40T05Sep
#print axioms SquareHex.MixedMoves.MixedFan40T05Sep.interiors
