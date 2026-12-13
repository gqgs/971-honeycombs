import MixedTemplateTransport
import MixedCertificateBlocks

namespace SquareHex.MixedMoves.MixedFan40T03
open Template
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

private def c0 : Col := ![(20,0),(0,0),(0,0),(0,0)]
private def c1 : Col := ![(0,0),(20,0),(0,0),(0,0)]
private def c2 : Col := ![(0,0),(0,0),(20,0),(0,0)]
private def c3 : Col := ![(0,0),(0,0),(0,0),(20,0)]
private def c4 : Col := ![(-20,0),(20,0),(20,0),(0,0)]
private def c5 : Col := ![(-20,0),(20,0),(0,0),(20,0)]
private def c6 : Col := ![(42,2),(-7,3),(3,3),(-12,-2)]
private def c7 : Col := ![(2,2),(33,3),(3,3),(-12,-2)]
private def c8 : Col := ![(42,2),(3,3),(-12,-2),(-7,3)]
private def c9 : Col := ![(22,2),(23,3),(-12,-2),(-7,3)]
private def c10 : Col := ![(28,8),(12,2),(7,-3),(-3,-3)]
private def c11 : Col := ![(8,8),(32,2),(7,-3),(-3,-3)]

private structure Row where
  tag : I4
  next : I4 → Fin 20
  code : I4 → Fin 22
  matrix : Mat
  parent : Fin 20
  color : I4

private def a0 : Row := ⟨0,![1,0,2,3],![0,0,2,4],![c0,c1,c2,c3],0,0⟩
private def a1 : Row := ⟨0,![0,1,4,5],![0,0,2,4],![c1,c0,c4,c5],0,0⟩
private def a2 : Row := ⟨0,![4,2,0,6],![0,0,2,5],![c0,c1,c3,c2],0,2⟩
private def a3 : Row := ⟨2,![5,3,7,0],![10,0,12,13],![c0,c1,c2,c6],0,3⟩
private def a4 : Row := ⟨0,![2,4,1,8],![0,0,2,5],![c1,c0,c5,c4],1,2⟩
private def a5 : Row := ⟨2,![3,5,9,1],![10,0,12,13],![c1,c0,c4,c7],1,3⟩
private def a6 : Row := ⟨3,![8,6,10,2],![16,0,18,19],![c0,c1,c3,c8],2,3⟩
private def a7 : Row := ⟨1,![9,7,3,11],![6,0,8,9],![c0,c1,c6,c2],3,2⟩
private def a8 : Row := ⟨3,![6,8,12,4],![16,0,18,19],![c1,c0,c5,c9],4,3⟩
private def a9 : Row := ⟨1,![7,9,5,13],![6,0,8,9],![c1,c0,c7,c4],5,2⟩
private def a10 : Row := ⟨3,![12,10,6,14],![16,0,18,19],![c0,c1,c8,c3],6,2⟩
private def a11 : Row := ⟨1,![13,11,15,7],![6,0,8,9],![c0,c1,c6,c10],7,3⟩
private def a12 : Row := ⟨3,![10,12,8,16],![16,0,18,19],![c1,c0,c9,c5],8,2⟩
private def a13 : Row := ⟨1,![11,13,17,9],![6,0,8,9],![c1,c0,c7,c11],9,3⟩
private def a14 : Row := ⟨0,![16,14,18,10],![0,0,2,5],![c0,c1,c8,c10],10,3⟩
private def a15 : Row := ⟨2,![17,15,11,18],![10,0,12,13],![c0,c1,c10,c6],11,2⟩
private def a16 : Row := ⟨0,![14,16,19,12],![0,0,2,5],![c1,c0,c9,c11],12,3⟩
private def a17 : Row := ⟨2,![15,17,13,19],![10,0,12,13],![c1,c0,c11,c7],13,2⟩
private def a18 : Row := ⟨0,![19,18,14,15],![0,0,2,4],![c0,c1,c10,c8],14,2⟩
private def a19 : Row := ⟨0,![18,19,16,17],![0,0,2,4],![c1,c0,c11,c9],16,2⟩

private def row (t : Fin 20) : Row := (if t.val < 10 then (if t.val < 5 then (if t.val < 2 then (if t.val < 1 then a0 else a1) else (if t.val < 3 then a2 else (if t.val < 4 then a3 else a4))) else (if t.val < 7 then (if t.val < 6 then a5 else a6) else (if t.val < 8 then a7 else (if t.val < 9 then a8 else a9)))) else (if t.val < 15 then (if t.val < 12 then (if t.val < 11 then a10 else a11) else (if t.val < 13 then a12 else (if t.val < 14 then a13 else a14))) else (if t.val < 17 then (if t.val < 16 then a15 else a16) else (if t.val < 18 then a17 else (if t.val < 19 then a18 else a19)))))

def atlas : Atlas (Fin 20) where
  root := 0
  omitted := 1
  denominator := 20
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
end SquareHex.MixedMoves.MixedFan40T03
#print axioms SquareHex.MixedMoves.MixedFan40T03.checked
