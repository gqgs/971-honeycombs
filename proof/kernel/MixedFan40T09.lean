import MixedTemplateTransport
import MixedCertificateBlocks

namespace SquareHex.MixedMoves.MixedFan40T09
open Template
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

private def c0 : Col := ![(1,0),(0,0),(0,0),(0,0)]
private def c1 : Col := ![(0,0),(1,0),(0,0),(0,0)]
private def c2 : Col := ![(0,0),(0,0),(1,0),(0,0)]
private def c3 : Col := ![(0,0),(0,0),(0,0),(1,0)]
private def c4 : Col := ![(-1,0),(1,0),(1,0),(0,0)]
private def c5 : Col := ![(-1,0),(1,0),(0,0),(1,0)]
private def c6 : Col := ![(-1,0),(0,0),(1,0),(1,0)]
private def c7 : Col := ![(-2,0),(1,0),(1,0),(1,0)]

private structure Row where
  tag : I4
  next : I4 → Fin 48
  code : I4 → Fin 22
  matrix : Mat
  parent : Fin 48
  color : I4

private def a0 : Row := ⟨0,![1,2,3,0],![0,1,2,0],![c0,c1,c2,c3],0,0⟩
private def a1 : Row := ⟨0,![0,4,5,1],![0,1,2,0],![c1,c0,c4,c5],0,0⟩
private def a2 : Row := ⟨0,![6,0,7,2],![0,1,2,0],![c0,c2,c1,c3],0,1⟩
private def a3 : Row := ⟨0,![5,8,0,3],![0,1,2,0],![c0,c1,c3,c2],0,2⟩
private def a4 : Row := ⟨0,![9,1,10,4],![0,1,2,0],![c1,c4,c0,c5],1,1⟩
private def a5 : Row := ⟨0,![3,11,1,5],![0,1,2,0],![c1,c0,c5,c4],1,2⟩
private def a6 : Row := ⟨0,![2,12,13,6],![0,1,2,0],![c2,c0,c4,c6],2,0⟩
private def a7 : Row := ⟨0,![13,14,2,7],![0,1,2,0],![c0,c2,c3,c1],2,2⟩
private def a8 : Row := ⟨0,![15,3,14,8],![0,1,2,0],![c0,c3,c1,c2],3,1⟩
private def a9 : Row := ⟨0,![4,16,17,9],![0,1,2,0],![c4,c1,c2,c7],4,0⟩
private def a10 : Row := ⟨0,![17,18,4,10],![0,1,2,0],![c1,c4,c5,c0],4,2⟩
private def a11 : Row := ⟨0,![19,5,18,11],![0,1,2,0],![c1,c5,c0,c4],5,1⟩
private def a12 : Row := ⟨0,![16,6,20,12],![0,1,2,0],![c2,c4,c0,c6],6,1⟩
private def a13 : Row := ⟨0,![7,21,6,13],![0,1,2,0],![c2,c0,c6,c4],6,2⟩
private def a14 : Row := ⟨0,![22,7,8,14],![0,1,2,0],![c0,c3,c2,c1],7,1⟩
private def a15 : Row := ⟨0,![8,23,22,15],![0,1,2,0],![c3,c0,c5,c6],8,0⟩
private def a16 : Row := ⟨0,![12,9,24,16],![0,1,2,0],![c4,c2,c1,c7],9,1⟩
private def a17 : Row := ⟨0,![10,25,9,17],![0,1,2,0],![c4,c1,c7,c2],9,2⟩
private def a18 : Row := ⟨0,![26,10,11,18],![0,1,2,0],![c1,c5,c4,c0],10,1⟩
private def a19 : Row := ⟨0,![11,27,26,19],![0,1,2,0],![c5,c1,c3,c7],11,0⟩
private def a20 : Row := ⟨0,![24,28,12,20],![0,1,2,0],![c2,c4,c6,c0],12,2⟩
private def a21 : Row := ⟨0,![29,13,28,21],![0,1,2,0],![c2,c6,c0,c4],13,1⟩
private def a22 : Row := ⟨0,![14,30,15,22],![0,1,2,0],![c3,c0,c6,c5],14,0⟩
private def a23 : Row := ⟨0,![27,15,31,23],![0,1,2,0],![c3,c5,c0,c6],15,1⟩
private def a24 : Row := ⟨0,![20,32,16,24],![0,1,2,0],![c4,c2,c7,c1],16,2⟩
private def a25 : Row := ⟨0,![33,17,32,25],![0,1,2,0],![c4,c7,c1,c2],17,1⟩
private def a26 : Row := ⟨0,![18,34,19,26],![0,1,2,0],![c5,c1,c7,c3],18,0⟩
private def a27 : Row := ⟨0,![23,19,35,27],![0,1,2,0],![c5,c3,c1,c7],19,1⟩
private def a28 : Row := ⟨0,![36,20,21,28],![0,1,2,0],![c2,c6,c4,c0],20,1⟩
private def a29 : Row := ⟨0,![21,37,36,29],![0,1,2,0],![c6,c2,c3,c7],21,0⟩
private def a30 : Row := ⟨0,![37,22,38,30],![0,1,2,0],![c3,c6,c0,c5],22,1⟩
private def a31 : Row := ⟨0,![35,38,23,31],![0,1,2,0],![c3,c5,c6,c0],23,2⟩
private def a32 : Row := ⟨0,![39,24,25,32],![0,1,2,0],![c4,c7,c2,c1],24,1⟩
private def a33 : Row := ⟨0,![25,40,39,33],![0,1,2,0],![c7,c4,c5,c6],25,0⟩
private def a34 : Row := ⟨0,![40,26,41,34],![0,1,2,0],![c5,c7,c1,c3],26,1⟩
private def a35 : Row := ⟨0,![31,41,27,35],![0,1,2,0],![c5,c3,c7,c1],27,2⟩
private def a36 : Row := ⟨0,![28,42,29,36],![0,1,2,0],![c6,c2,c7,c3],28,0⟩
private def a37 : Row := ⟨0,![30,29,43,37],![0,1,2,0],![c6,c3,c2,c7],29,1⟩
private def a38 : Row := ⟨0,![43,31,30,38],![0,1,2,0],![c3,c6,c5,c0],30,2⟩
private def a39 : Row := ⟨0,![32,44,33,39],![0,1,2,0],![c7,c4,c6,c5],32,0⟩
private def a40 : Row := ⟨0,![34,33,45,40],![0,1,2,0],![c7,c5,c4,c6],33,1⟩
private def a41 : Row := ⟨0,![45,35,34,41],![0,1,2,0],![c5,c7,c3,c1],34,2⟩
private def a42 : Row := ⟨0,![44,36,46,42],![0,1,2,0],![c6,c7,c2,c3],36,1⟩
private def a43 : Row := ⟨0,![38,46,37,43],![0,1,2,0],![c6,c3,c7,c2],37,2⟩
private def a44 : Row := ⟨0,![42,39,47,44],![0,1,2,0],![c7,c6,c4,c5],39,1⟩
private def a45 : Row := ⟨0,![41,47,40,45],![0,1,2,0],![c7,c5,c6,c4],40,2⟩
private def a46 : Row := ⟨0,![47,43,42,46],![0,1,2,0],![c6,c7,c3,c2],42,2⟩
private def a47 : Row := ⟨0,![46,45,44,47],![0,1,2,0],![c7,c6,c5,c4],44,2⟩

private def row (t : Fin 48) : Row := (if t.val < 24 then (if t.val < 12 then (if t.val < 6 then (if t.val < 3 then (if t.val < 1 then a0 else (if t.val < 2 then a1 else a2)) else (if t.val < 4 then a3 else (if t.val < 5 then a4 else a5))) else (if t.val < 9 then (if t.val < 7 then a6 else (if t.val < 8 then a7 else a8)) else (if t.val < 10 then a9 else (if t.val < 11 then a10 else a11)))) else (if t.val < 18 then (if t.val < 15 then (if t.val < 13 then a12 else (if t.val < 14 then a13 else a14)) else (if t.val < 16 then a15 else (if t.val < 17 then a16 else a17))) else (if t.val < 21 then (if t.val < 19 then a18 else (if t.val < 20 then a19 else a20)) else (if t.val < 22 then a21 else (if t.val < 23 then a22 else a23))))) else (if t.val < 36 then (if t.val < 30 then (if t.val < 27 then (if t.val < 25 then a24 else (if t.val < 26 then a25 else a26)) else (if t.val < 28 then a27 else (if t.val < 29 then a28 else a29))) else (if t.val < 33 then (if t.val < 31 then a30 else (if t.val < 32 then a31 else a32)) else (if t.val < 34 then a33 else (if t.val < 35 then a34 else a35)))) else (if t.val < 42 then (if t.val < 39 then (if t.val < 37 then a36 else (if t.val < 38 then a37 else a38)) else (if t.val < 40 then a39 else (if t.val < 41 then a40 else a41))) else (if t.val < 45 then (if t.val < 43 then a42 else (if t.val < 44 then a43 else a44)) else (if t.val < 46 then a45 else (if t.val < 47 then a46 else a47))))))

def atlas : Atlas (Fin 48) where
  root := 0
  omitted := 3
  denominator := 1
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
end SquareHex.MixedMoves.MixedFan40T09
#print axioms SquareHex.MixedMoves.MixedFan40T09.checked
