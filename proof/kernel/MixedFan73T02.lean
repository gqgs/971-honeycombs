import MixedTemplateTransport
import MixedCertificateBlocks

namespace SquareHex.MixedMoves.MixedFan73T02
open Template
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

private def c0 : Col := ![(48,0),(0,0),(0,0),(0,0)]
private def c1 : Col := ![(0,0),(48,0),(0,0),(0,0)]
private def c2 : Col := ![(0,0),(0,0),(48,0),(0,0)]
private def c3 : Col := ![(0,0),(0,0),(0,0),(48,0)]
private def c4 : Col := ![(-48,0),(48,0),(48,0),(0,0)]
private def c5 : Col := ![(-48,0),(48,0),(0,0),(48,0)]
private def c6 : Col := ![(96,0),(6,6),(6,6),(-48,0)]
private def c7 : Col := ![(48,0),(54,6),(6,6),(-48,0)]
private def c8 : Col := ![(90,6),(-6,6),(-18,-6),(18,6)]
private def c9 : Col := ![(-6,6),(90,6),(-18,-6),(18,6)]
private def c10 : Col := ![(126,18),(21,9),(9,-3),(-18,-6)]
private def c11 : Col := ![(30,18),(117,9),(9,-3),(-18,-6)]
private def c12 : Col := ![(120,8),(24,8),(-48,0),(0,0)]
private def c13 : Col := ![(72,8),(72,8),(-48,0),(0,0)]

private structure Row where
  tag : I4
  next : I4 → Fin 24
  code : I4 → Fin 22
  matrix : Mat
  parent : Fin 24
  color : I4

private def a0 : Row := ⟨0,![1,0,2,3],![0,0,2,3],![c0,c1,c2,c3],0,0⟩
private def a1 : Row := ⟨0,![0,1,4,5],![0,0,2,3],![c1,c0,c4,c5],0,0⟩
private def a2 : Row := ⟨0,![4,2,0,6],![0,0,2,4],![c0,c1,c3,c2],0,2⟩
private def a3 : Row := ⟨0,![5,3,7,0],![0,0,2,3],![c0,c1,c2,c6],0,3⟩
private def a4 : Row := ⟨0,![2,4,1,8],![0,0,2,4],![c1,c0,c5,c4],1,2⟩
private def a5 : Row := ⟨0,![3,5,9,1],![0,0,2,3],![c1,c0,c4,c7],1,3⟩
private def a6 : Row := ⟨2,![8,6,10,2],![10,0,12,13],![c0,c1,c3,c8],2,3⟩
private def a7 : Row := ⟨0,![9,7,3,11],![0,0,2,4],![c0,c1,c6,c2],3,2⟩
private def a8 : Row := ⟨2,![6,8,12,4],![10,0,12,13],![c1,c0,c5,c9],4,3⟩
private def a9 : Row := ⟨0,![7,9,5,13],![0,0,2,4],![c1,c0,c7,c4],5,2⟩
private def a10 : Row := ⟨1,![12,10,6,14],![6,0,8,9],![c0,c1,c8,c3],6,2⟩
private def a11 : Row := ⟨2,![13,11,15,7],![10,0,12,13],![c0,c1,c6,c10],7,3⟩
private def a12 : Row := ⟨1,![10,12,8,16],![6,0,8,9],![c1,c0,c9,c5],8,2⟩
private def a13 : Row := ⟨2,![11,13,17,9],![10,0,12,13],![c1,c0,c7,c11],9,3⟩
private def a14 : Row := ⟨1,![16,14,18,10],![6,0,8,9],![c0,c1,c8,c12],10,3⟩
private def a15 : Row := ⟨1,![17,15,11,19],![6,0,8,9],![c0,c1,c10,c6],11,2⟩
private def a16 : Row := ⟨1,![14,16,20,12],![6,0,8,9],![c1,c0,c9,c13],12,3⟩
private def a17 : Row := ⟨1,![15,17,13,21],![6,0,8,9],![c1,c0,c11,c7],13,2⟩
private def a18 : Row := ⟨2,![20,18,14,22],![10,0,12,14],![c0,c1,c12,c8],14,2⟩
private def a19 : Row := ⟨1,![21,19,22,15],![6,0,8,9],![c0,c1,c10,c12],15,3⟩
private def a20 : Row := ⟨2,![18,20,16,23],![10,0,12,14],![c1,c0,c13,c9],16,2⟩
private def a21 : Row := ⟨1,![19,21,23,17],![6,0,8,9],![c1,c0,c11,c13],17,3⟩
private def a22 : Row := ⟨2,![23,22,19,18],![10,0,12,14],![c0,c1,c12,c10],18,3⟩
private def a23 : Row := ⟨2,![22,23,21,20],![10,0,12,14],![c1,c0,c13,c11],20,3⟩

private def row (t : Fin 24) : Row := (if t.val < 12 then (if t.val < 6 then (if t.val < 3 then (if t.val < 1 then a0 else (if t.val < 2 then a1 else a2)) else (if t.val < 4 then a3 else (if t.val < 5 then a4 else a5))) else (if t.val < 9 then (if t.val < 7 then a6 else (if t.val < 8 then a7 else a8)) else (if t.val < 10 then a9 else (if t.val < 11 then a10 else a11)))) else (if t.val < 18 then (if t.val < 15 then (if t.val < 13 then a12 else (if t.val < 14 then a13 else a14)) else (if t.val < 16 then a15 else (if t.val < 17 then a16 else a17))) else (if t.val < 21 then (if t.val < 19 then a18 else (if t.val < 20 then a19 else a20)) else (if t.val < 22 then a21 else (if t.val < 23 then a22 else a23)))))

def atlas : Atlas (Fin 24) where
  root := 0
  omitted := 1
  denominator := 48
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
end SquareHex.MixedMoves.MixedFan73T02
#print axioms SquareHex.MixedMoves.MixedFan73T02.checked
