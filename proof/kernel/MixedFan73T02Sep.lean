import MixedFan73T02
import MixedTemplateSeparation
import MixedCertificateBlocks

namespace SquareHex.MixedMoves.MixedFan73T02Sep
open Template MixedFan73T02
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

private def w0 : Col := ![(1,0),(-1,0),(1,0),(1,0)]
private def w1 : Col := ![(0,0),(0,0),(1,0),(-1,0)]
private def w2 : Col := ![(0,0),(0,0),(0,0),(1,0)]
private def w3 : Col := ![(0,0),(0,0),(1,0),(0,0)]
private def w4 : Col := ![(0,0),(0,0),(8,0),(9,1)]
private def w5 : Col := ![(0,0),(0,0),(4,0),(-3,1)]
private def w6 : Col := ![(0,0),(0,0),(8,0),(1,1)]
private def w7 : Col := ![(0,0),(0,0),(1,0),(1,0)]
private def w8 : Col := ![(0,0),(0,0),(8,0),(7,-1)]
private def w9 : Col := ![(0,0),(0,0),(6,0),(3,1)]
private def w10 : Col := ![(0,0),(0,0),(8,0),(-7,1)]
private def w11 : Col := ![(0,0),(0,0),(24,0),(-9,-1)]
private def v0 : Col := ![(48,0),(0,0),(0,0),(0,0)]
private def v1 : Col := ![(48,0),(48,0),(0,0),(0,0)]
private def v2 : Col := ![(0,0),(48,0),(48,0),(0,0)]
private def v3 : Col := ![(-48,0),(48,0),(48,0),(48,0)]
private def v4 : Col := ![(0,0),(48,0),(0,0),(0,0)]
private def v5 : Col := ![(0,0),(48,0),(0,0),(48,0)]
private def v6 : Col := ![(48,0),(54,6),(54,6),(-48,0)]
private def v7 : Col := ![(36,12),(84,12),(-36,-12),(84,12)]
private def v8 : Col := ![(96,0),(54,6),(6,6),(-48,0)]
private def v9 : Col := ![(42,6),(42,6),(-18,-6),(18,6)]
private def v10 : Col := ![(204,36),(144,24),(24,0),(-84,-12)]
private def v11 : Col := ![(156,20),(108,20),(-84,-12),(36,12)]
private def v12 : Col := ![(78,18),(69,9),(9,-3),(-18,-6)]
private def v13 : Col := ![(120,8),(72,8),(-48,0),(0,0)]
private def v14 : Col := ![(228,44),(162,26),(-30,-6),(-36,-12)]
private def wallRow (t : Fin 12) : Col := (if t.val<6 then (if t.val<3 then (if t.val<1 then w0 else (if t.val<2 then w1 else w2)) else (if t.val<4 then w3 else (if t.val<5 then w4 else w5))) else (if t.val<9 then (if t.val<7 then w6 else (if t.val<8 then w7 else w8)) else (if t.val<10 then w9 else (if t.val<11 then w10 else w11))))
private def cornersOf (t : Fin 24) : I4 → Col := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then ![v0,v1,v2,v3] else (if t.val<2 then ![v4,v1,v2,v3] else ![v0,v1,v5,v3])) else (if t.val<4 then ![v0,v1,v2,v6] else (if t.val<5 then ![v4,v1,v5,v3] else ![v4,v1,v2,v6]))) else (if t.val<9 then (if t.val<7 then ![v0,v1,v5,v7] else (if t.val<8 then ![v0,v1,v8,v6] else ![v4,v1,v5,v7])) else (if t.val<10 then ![v4,v1,v8,v6] else (if t.val<11 then ![v0,v1,v9,v7] else ![v0,v1,v8,v10])))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then ![v4,v1,v9,v7] else (if t.val<14 then ![v4,v1,v8,v10] else ![v0,v1,v9,v11])) else (if t.val<16 then ![v0,v1,v12,v10] else (if t.val<17 then ![v4,v1,v9,v11] else ![v4,v1,v12,v10]))) else (if t.val<21 then (if t.val<19 then ![v0,v1,v13,v11] else (if t.val<20 then ![v0,v1,v12,v14] else ![v4,v1,v13,v11])) else (if t.val<22 then ![v4,v1,v12,v14] else (if t.val<23 then ![v0,v1,v13,v14] else ![v4,v1,v13,v14])))))
private def plus (t : Fin 24) : ℕ := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 7 else (if t.val<2 then 6 else 13)) else (if t.val<4 then 19 else (if t.val<5 then 12 else 18))) else (if t.val<9 then (if t.val<7 then 37 else (if t.val<8 then 67 else 36)) else (if t.val<10 then 66 else (if t.val<11 then 133 else 259)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 132 else (if t.val<14 then 258 else 517)) else (if t.val<16 then 1027 else (if t.val<17 then 516 else 1026))) else (if t.val<21 then (if t.val<19 then 5 else (if t.val<20 then 2051 else 4)) else (if t.val<22 then 2050 else (if t.val<23 then 1 else 0)))))
private def minus (t : Fin 24) : ℕ := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 0 else (if t.val<2 then 1 else 2)) else (if t.val<4 then 4 else (if t.val<5 then 3 else 5))) else (if t.val<9 then (if t.val<7 then 10 else (if t.val<8 then 20 else 11)) else (if t.val<10 then 21 else (if t.val<11 then 42 else 84)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 43 else (if t.val<14 then 85 else 170)) else (if t.val<16 then 340 else (if t.val<17 then 171 else 341))) else (if t.val<21 then (if t.val<19 then 682 else (if t.val<20 then 1364 else 683)) else (if t.val<22 then 1365 else (if t.val<23 then 3412 else 3413)))))
def bank : Bank (Fin 24) 12 := ⟨wallRow,cornersOf,plus,minus⟩

private abbrev signs (t : Fin 24) := ∀ w : Fin 12, ((bank.plus t).testBit w.val → ∀ j,nonnegative true (zdot true (bank.row w) (bank.point t j))) ∧ ((bank.minus t).testBit w.val → ∀ j,nonnegative true (zscale (-1) (zdot true (bank.row w) (bank.point t j))))
private theorem signsB0 : block signs 0 := by decide
private theorem signsB1 : block signs 1 := by decide
private theorem signsB2 : block signs 2 := by decide
private theorem signsB3 : block signs 3 := by decide
private theorem signsB4 : block signs 4 := by decide
private theorem signsB5 : block signs 5 := by decide
private theorem signsAll : ∀ t,signs t := by
  refine from_blocks (k:=6) signs (by decide) ?_
  intro i; fin_cases i
  · exact signsB0
  · exact signsB1
  · exact signsB2
  · exact signsB3
  · exact signsB4
  · exact signsB5

private abbrev masks (t : Fin 24) := ∀ u : Fin 24, t≠u → bank.overlap t u
private theorem masksB0 : block masks 0 := by decide
private theorem masksB1 : block masks 1 := by decide
private theorem masksB2 : block masks 2 := by decide
private theorem masksB3 : block masks 3 := by decide
private theorem masksB4 : block masks 4 := by decide
private theorem masksB5 : block masks 5 := by decide
private theorem masksAll : ∀ t,masks t := by
  refine from_blocks (k:=6) masks (by decide) ?_
  intro i; fin_cases i
  · exact masksB0
  · exact masksB1
  · exact masksB2
  · exact masksB3
  · exact masksB4
  · exact masksB5

private abbrev coordinates (t : Fin 24) := ∀ j i,bank.point t j i=cornerNum atlas t j i
private theorem coordinatesB0 : block coordinates 0 := by decide
private theorem coordinatesB1 : block coordinates 1 := by decide
private theorem coordinatesB2 : block coordinates 2 := by decide
private theorem coordinatesB3 : block coordinates 3 := by decide
private theorem coordinatesB4 : block coordinates 4 := by decide
private theorem coordinatesB5 : block coordinates 5 := by decide
private theorem coordinatesAll : ∀ t,coordinates t := by
  refine from_blocks (k:=6) coordinates (by decide) ?_
  intro i; fin_cases i
  · exact coordinatesB0
  · exact coordinatesB1
  · exact coordinatesB2
  · exact coordinatesB3
  · exact coordinatesB4
  · exact coordinatesB5

theorem separated : Separated true atlas bank where
  points := coordinatesAll
  proper := by decide
  width := by decide
  sides := signsAll
  cover := masksAll

theorem interiors {t u : Fin 24} (ne : t≠u) :
    Disjoint (interior (Panels.cone (developedRay checked t)))
      (interior (Panels.cone (developedRay checked u))) := interior_disjoint checked separated ne

end
end SquareHex.MixedMoves.MixedFan73T02Sep
#print axioms SquareHex.MixedMoves.MixedFan73T02Sep.interiors
