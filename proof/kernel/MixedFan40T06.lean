import MixedTemplateTransport
import MixedCertificateBlocks

namespace SquareHex.MixedMoves.MixedFan40T06
open Template
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

private def c0 : Col := ![(2,0),(0,0),(0,0),(0,0)]
private def c1 : Col := ![(0,0),(2,0),(0,0),(0,0)]
private def c2 : Col := ![(0,0),(0,0),(2,0),(0,0)]
private def c3 : Col := ![(0,0),(0,0),(0,0),(2,0)]
private def c4 : Col := ![(-4,0),(4,0),(2,0),(0,0)]
private def c5 : Col := ![(-2,0),(2,0),(0,0),(2,0)]
private def c6 : Col := ![(7,-1),(-3,1),(-3,1),(-2,0)]
private def c7 : Col := ![(5,-1),(-1,1),(-3,1),(-2,0)]
private def c8 : Col := ![(-4,0),(2,0),(4,0),(0,0)]
private def c9 : Col := ![(-2,0),(0,0),(2,0),(2,0)]
private def c10 : Col := ![(-6,0),(4,0),(4,0),(0,0)]
private def c11 : Col := ![(-6,0),(4,0),(2,0),(2,0)]
private def c12 : Col := ![(5,-1),(-3,1),(-1,1),(-2,0)]
private def c13 : Col := ![(1,-1),(1,1),(-1,1),(-2,0)]
private def c14 : Col := ![(-6,0),(2,0),(4,0),(2,0)]
private def c15 : Col := ![(-8,0),(4,0),(4,0),(2,0)]
private def c16 : Col := ![(1,-1),(-1,1),(1,1),(-2,0)]
private def c17 : Col := ![(-1,-1),(1,1),(1,1),(-2,0)]

private structure Row where
  tag : I4
  next : I4 → Fin 24
  code : I4 → Fin 22
  matrix : Mat
  parent : Fin 24
  color : I4

private def a0 : Row := ⟨1,![1,2,0,3],![6,7,0,9],![c0,c1,c2,c3],0,0⟩
private def a1 : Row := ⟨1,![0,4,1,5],![6,7,0,9],![c1,c0,c4,c5],0,0⟩
private def a2 : Row := ⟨1,![6,0,2,7],![6,7,0,9],![c0,c2,c1,c3],0,1⟩
private def a3 : Row := ⟨1,![5,7,3,0],![6,7,0,9],![c0,c1,c2,c6],0,3⟩
private def a4 : Row := ⟨1,![8,1,4,9],![6,7,0,9],![c1,c4,c0,c5],1,1⟩
private def a5 : Row := ⟨1,![3,9,5,1],![6,7,0,9],![c1,c0,c4,c7],1,3⟩
private def a6 : Row := ⟨1,![2,10,6,11],![6,7,0,9],![c2,c0,c8,c9],2,0⟩
private def a7 : Row := ⟨1,![11,3,7,2],![6,7,0,9],![c0,c2,c1,c6],2,3⟩
private def a8 : Row := ⟨1,![4,12,8,13],![6,7,0,9],![c4,c1,c10,c11],4,0⟩
private def a9 : Row := ⟨1,![13,5,9,4],![6,7,0,9],![c1,c4,c0,c7],4,3⟩
private def a10 : Row := ⟨1,![14,6,10,15],![6,7,0,9],![c2,c8,c0,c9],6,1⟩
private def a11 : Row := ⟨1,![7,15,11,6],![6,7,0,9],![c2,c0,c8,c12],6,3⟩
private def a12 : Row := ⟨1,![16,8,12,17],![6,7,0,9],![c4,c10,c1,c11],8,1⟩
private def a13 : Row := ⟨1,![9,17,13,8],![6,7,0,9],![c4,c1,c10,c13],8,3⟩
private def a14 : Row := ⟨1,![10,18,14,19],![6,7,0,9],![c8,c2,c10,c14],10,0⟩
private def a15 : Row := ⟨1,![19,11,15,10],![6,7,0,9],![c2,c8,c0,c12],10,3⟩
private def a16 : Row := ⟨1,![12,20,16,21],![6,7,0,9],![c10,c4,c8,c15],12,0⟩
private def a17 : Row := ⟨1,![21,13,17,12],![6,7,0,9],![c4,c10,c1,c13],12,3⟩
private def a18 : Row := ⟨1,![20,14,18,22],![6,7,0,9],![c8,c10,c2,c14],14,1⟩
private def a19 : Row := ⟨1,![15,22,19,14],![6,7,0,9],![c8,c2,c10,c16],14,3⟩
private def a20 : Row := ⟨1,![18,16,20,23],![6,7,0,9],![c10,c8,c4,c15],16,1⟩
private def a21 : Row := ⟨1,![17,23,21,16],![6,7,0,9],![c10,c4,c8,c17],16,3⟩
private def a22 : Row := ⟨1,![23,19,22,18],![6,7,0,9],![c8,c10,c2,c16],18,3⟩
private def a23 : Row := ⟨1,![22,21,23,20],![6,7,0,9],![c10,c8,c4,c17],20,3⟩

private def row (t : Fin 24) : Row := (if t.val < 12 then (if t.val < 6 then (if t.val < 3 then (if t.val < 1 then a0 else (if t.val < 2 then a1 else a2)) else (if t.val < 4 then a3 else (if t.val < 5 then a4 else a5))) else (if t.val < 9 then (if t.val < 7 then a6 else (if t.val < 8 then a7 else a8)) else (if t.val < 10 then a9 else (if t.val < 11 then a10 else a11)))) else (if t.val < 18 then (if t.val < 15 then (if t.val < 13 then a12 else (if t.val < 14 then a13 else a14)) else (if t.val < 16 then a15 else (if t.val < 17 then a16 else a17))) else (if t.val < 21 then (if t.val < 19 then a18 else (if t.val < 20 then a19 else a20)) else (if t.val < 22 then a21 else (if t.val < 23 then a22 else a23)))))

def atlas : Atlas (Fin 24) where
  root := 0
  omitted := 2
  denominator := 2
  tag t := (row t).tag
  turn t := (row t).next
  letter t := (row t).code
  entry t := (row t).matrix

theorem checked : Checked false atlas where
  positive := by decide
  start := by unfold origin; decide
  labels := by unfold typed; decide
  paths := paths_of_parents atlas (fun t=>(row t).parent) (fun t=>(row t).color) (by decide)
  products := by
    intro t; fin_cases t <;> decide +revert

end
end SquareHex.MixedMoves.MixedFan40T06
#print axioms SquareHex.MixedMoves.MixedFan40T06.checked
