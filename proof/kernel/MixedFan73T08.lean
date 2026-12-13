import MixedTemplateTransport
import MixedCertificateBlocks

namespace SquareHex.MixedMoves.MixedFan73T08
open Template
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

private def c0 : Col := ![(16,0),(0,0),(0,0),(0,0)]
private def c1 : Col := ![(0,0),(16,0),(0,0),(0,0)]
private def c2 : Col := ![(0,0),(0,0),(16,0),(0,0)]
private def c3 : Col := ![(0,0),(0,0),(0,0),(16,0)]
private def c4 : Col := ![(-16,0),(16,0),(16,0),(0,0)]
private def c5 : Col := ![(-32,0),(32,0),(0,0),(16,0)]
private def c6 : Col := ![(48,0),(-13,3),(3,3),(-16,0)]
private def c7 : Col := ![(16,0),(19,3),(3,3),(-16,0)]
private def c8 : Col := ![(-16,0),(0,0),(16,0),(16,0)]
private def c9 : Col := ![(-48,0),(32,0),(16,0),(16,0)]
private def c10 : Col := ![(32,0),(-13,3),(19,3),(-16,0)]
private def c11 : Col := ![(0,0),(19,3),(19,3),(-16,0)]

private structure Row where
  tag : I4
  next : I4 → Fin 16
  code : I4 → Fin 22
  matrix : Mat
  parent : Fin 16
  color : I4

private def a0 : Row := ⟨2,![1,2,0,3],![10,11,0,14],![c0,c1,c2,c3],0,0⟩
private def a1 : Row := ⟨2,![0,4,1,5],![10,11,0,14],![c1,c0,c4,c5],0,0⟩
private def a2 : Row := ⟨3,![6,0,2,7],![16,17,0,21],![c0,c2,c1,c3],0,1⟩
private def a3 : Row := ⟨2,![5,7,3,0],![10,11,0,14],![c0,c1,c2,c6],0,3⟩
private def a4 : Row := ⟨3,![8,1,4,9],![16,17,0,21],![c1,c4,c0,c5],1,1⟩
private def a5 : Row := ⟨2,![3,9,5,1],![10,11,0,14],![c1,c0,c4,c7],1,3⟩
private def a6 : Row := ⟨3,![2,10,6,11],![16,17,0,21],![c2,c0,c4,c8],2,0⟩
private def a7 : Row := ⟨3,![11,3,7,2],![16,17,0,21],![c0,c2,c1,c6],2,3⟩
private def a8 : Row := ⟨3,![4,12,8,13],![16,17,0,21],![c4,c1,c2,c9],4,0⟩
private def a9 : Row := ⟨3,![13,5,9,4],![16,17,0,21],![c1,c4,c0,c7],4,3⟩
private def a10 : Row := ⟨2,![12,6,10,14],![10,11,0,14],![c2,c4,c0,c8],6,1⟩
private def a11 : Row := ⟨3,![7,14,11,6],![16,17,0,21],![c2,c0,c4,c10],6,3⟩
private def a12 : Row := ⟨2,![10,8,12,15],![10,11,0,14],![c4,c2,c1,c9],8,1⟩
private def a13 : Row := ⟨3,![9,15,13,8],![16,17,0,21],![c4,c1,c2,c11],8,3⟩
private def a14 : Row := ⟨2,![15,11,14,10],![10,11,0,14],![c2,c4,c0,c10],10,3⟩
private def a15 : Row := ⟨2,![14,13,15,12],![10,11,0,14],![c4,c2,c1,c11],12,3⟩

private def row (t : Fin 16) : Row := (if t.val < 8 then (if t.val < 4 then (if t.val < 2 then (if t.val < 1 then a0 else a1) else (if t.val < 3 then a2 else a3)) else (if t.val < 6 then (if t.val < 5 then a4 else a5) else (if t.val < 7 then a6 else a7))) else (if t.val < 12 then (if t.val < 10 then (if t.val < 9 then a8 else a9) else (if t.val < 11 then a10 else a11)) else (if t.val < 14 then (if t.val < 13 then a12 else a13) else (if t.val < 15 then a14 else a15))))

def atlas : Atlas (Fin 16) where
  root := 0
  omitted := 2
  denominator := 16
  tag t := (row t).tag
  turn t := (row t).next
  letter t := (row t).code
  entry t := (row t).matrix

theorem checked : Checked true atlas where
  positive := by decide
  start := by unfold origin; decide
  labels := by unfold typed; decide
  paths := paths_of_parents atlas (fun t=>(row t).parent) (fun t=>(row t).color) (by decide)
  products := by
    intro t; fin_cases t <;> decide +revert

end
end SquareHex.MixedMoves.MixedFan73T08
#print axioms SquareHex.MixedMoves.MixedFan73T08.checked
