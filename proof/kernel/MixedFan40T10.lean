import MixedTemplateTransport
import MixedCertificateBlocks

namespace SquareHex.MixedMoves.MixedFan40T10
open Template
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

private def c0 : Col := ![(1,0),(0,0),(0,0),(0,0)]
private def c1 : Col := ![(0,0),(1,0),(0,0),(0,0)]
private def c2 : Col := ![(0,0),(0,0),(1,0),(0,0)]
private def c3 : Col := ![(0,0),(0,0),(0,0),(1,0)]
private def c4 : Col := ![(-2,0),(2,0),(1,0),(0,0)]
private def c5 : Col := ![(-1,0),(1,0),(0,0),(1,0)]
private def c6 : Col := ![(-2,0),(1,0),(2,0),(0,0)]
private def c7 : Col := ![(-1,0),(0,0),(1,0),(1,0)]
private def c8 : Col := ![(-3,0),(2,0),(2,0),(0,0)]
private def c9 : Col := ![(-3,0),(2,0),(1,0),(1,0)]
private def c10 : Col := ![(-3,0),(1,0),(2,0),(1,0)]
private def c11 : Col := ![(-4,0),(2,0),(2,0),(1,0)]

private structure Row where
  tag : I4
  next : I4 → Fin 72
  code : I4 → Fin 22
  matrix : Mat
  parent : Fin 72
  color : I4

private def a0 : Row := ⟨1,![1,2,3,0],![6,7,8,0],![c0,c1,c2,c3],0,0⟩
private def a1 : Row := ⟨1,![0,4,5,1],![6,7,8,0],![c1,c0,c4,c5],0,0⟩
private def a2 : Row := ⟨1,![6,0,7,2],![6,7,8,0],![c0,c2,c1,c3],0,1⟩
private def a3 : Row := ⟨2,![5,8,0,3],![10,11,12,0],![c0,c1,c3,c2],0,2⟩
private def a4 : Row := ⟨1,![9,1,10,4],![6,7,8,0],![c1,c4,c0,c5],1,1⟩
private def a5 : Row := ⟨2,![3,11,1,5],![10,11,12,0],![c1,c0,c5,c4],1,2⟩
private def a6 : Row := ⟨1,![2,12,13,6],![6,7,8,0],![c2,c0,c6,c7],2,0⟩
private def a7 : Row := ⟨2,![13,14,2,7],![10,11,12,0],![c0,c2,c3,c1],2,2⟩
private def a8 : Row := ⟨3,![15,3,14,8],![16,17,18,0],![c0,c3,c1,c2],3,1⟩
private def a9 : Row := ⟨1,![4,16,17,9],![6,7,8,0],![c4,c1,c8,c9],4,0⟩
private def a10 : Row := ⟨2,![17,18,4,10],![10,11,12,0],![c1,c4,c5,c0],4,2⟩
private def a11 : Row := ⟨3,![19,5,18,11],![16,17,18,0],![c1,c5,c0,c4],5,1⟩
private def a12 : Row := ⟨1,![20,6,21,12],![6,7,8,0],![c2,c6,c0,c7],6,1⟩
private def a13 : Row := ⟨2,![7,22,6,13],![10,11,12,0],![c2,c0,c7,c6],6,2⟩
private def a14 : Row := ⟨3,![23,7,8,14],![16,17,18,0],![c0,c3,c2,c1],7,1⟩
private def a15 : Row := ⟨3,![8,24,23,15],![16,17,18,0],![c3,c0,c5,c7],8,0⟩
private def a16 : Row := ⟨1,![25,9,26,16],![6,7,8,0],![c4,c8,c1,c9],9,1⟩
private def a17 : Row := ⟨2,![10,27,9,17],![10,11,12,0],![c4,c1,c9,c8],9,2⟩
private def a18 : Row := ⟨3,![28,10,11,18],![16,17,18,0],![c1,c5,c4,c0],10,1⟩
private def a19 : Row := ⟨3,![11,29,28,19],![16,17,18,0],![c5,c1,c3,c9],11,0⟩
private def a20 : Row := ⟨1,![12,30,31,20],![6,7,8,0],![c6,c2,c8,c10],12,0⟩
private def a21 : Row := ⟨2,![31,32,12,21],![10,11,12,0],![c2,c6,c7,c0],12,2⟩
private def a22 : Row := ⟨3,![33,13,32,22],![16,17,18,0],![c2,c7,c0,c6],13,1⟩
private def a23 : Row := ⟨3,![14,34,15,23],![16,17,18,0],![c3,c0,c7,c5],14,0⟩
private def a24 : Row := ⟨2,![29,15,35,24],![10,11,12,0],![c3,c5,c0,c7],15,1⟩
private def a25 : Row := ⟨1,![16,36,37,25],![6,7,8,0],![c8,c4,c6,c11],16,0⟩
private def a26 : Row := ⟨2,![37,38,16,26],![10,11,12,0],![c4,c8,c9,c1],16,2⟩
private def a27 : Row := ⟨3,![39,17,38,27],![16,17,18,0],![c4,c9,c1,c8],17,1⟩
private def a28 : Row := ⟨3,![18,40,19,28],![16,17,18,0],![c5,c1,c9,c3],18,0⟩
private def a29 : Row := ⟨2,![24,19,41,29],![10,11,12,0],![c5,c3,c1,c9],19,1⟩
private def a30 : Row := ⟨1,![36,20,42,30],![6,7,8,0],![c6,c8,c2,c10],20,1⟩
private def a31 : Row := ⟨2,![21,43,20,31],![10,11,12,0],![c6,c2,c10,c8],20,2⟩
private def a32 : Row := ⟨3,![44,21,22,32],![16,17,18,0],![c2,c7,c6,c0],21,1⟩
private def a33 : Row := ⟨3,![22,45,44,33],![16,17,18,0],![c7,c2,c3,c10],22,0⟩
private def a34 : Row := ⟨2,![45,23,46,34],![10,11,12,0],![c3,c7,c0,c5],23,1⟩
private def a35 : Row := ⟨1,![41,46,24,35],![6,7,8,0],![c3,c5,c7,c0],24,2⟩
private def a36 : Row := ⟨1,![30,25,47,36],![6,7,8,0],![c8,c6,c4,c11],25,1⟩
private def a37 : Row := ⟨2,![26,48,25,37],![10,11,12,0],![c8,c4,c11,c6],25,2⟩
private def a38 : Row := ⟨3,![49,26,27,38],![16,17,18,0],![c4,c9,c8,c1],26,1⟩
private def a39 : Row := ⟨3,![27,50,49,39],![16,17,18,0],![c9,c4,c5,c11],27,0⟩
private def a40 : Row := ⟨2,![50,28,51,40],![10,11,12,0],![c5,c9,c1,c3],28,1⟩
private def a41 : Row := ⟨1,![35,51,29,41],![6,7,8,0],![c5,c3,c9,c1],29,2⟩
private def a42 : Row := ⟨2,![47,52,30,42],![10,11,12,0],![c6,c8,c10,c2],30,2⟩
private def a43 : Row := ⟨3,![53,31,52,43],![16,17,18,0],![c6,c10,c2,c8],31,1⟩
private def a44 : Row := ⟨3,![32,54,33,44],![16,17,18,0],![c7,c2,c10,c3],32,0⟩
private def a45 : Row := ⟨2,![34,33,55,45],![10,11,12,0],![c7,c3,c2,c10],33,1⟩
private def a46 : Row := ⟨1,![55,35,34,46],![6,7,8,0],![c3,c7,c5,c0],34,2⟩
private def a47 : Row := ⟨2,![42,56,36,47],![10,11,12,0],![c8,c6,c11,c4],36,2⟩
private def a48 : Row := ⟨3,![57,37,56,48],![16,17,18,0],![c8,c11,c4,c6],37,1⟩
private def a49 : Row := ⟨3,![38,58,39,49],![16,17,18,0],![c9,c4,c11,c5],38,0⟩
private def a50 : Row := ⟨2,![40,39,59,50],![10,11,12,0],![c9,c5,c4,c11],39,1⟩
private def a51 : Row := ⟨1,![59,41,40,51],![6,7,8,0],![c5,c9,c3,c1],40,2⟩
private def a52 : Row := ⟨3,![60,42,43,52],![16,17,18,0],![c6,c10,c8,c2],42,1⟩
private def a53 : Row := ⟨3,![43,61,60,53],![16,17,18,0],![c10,c6,c7,c11],43,0⟩
private def a54 : Row := ⟨2,![61,44,62,54],![10,11,12,0],![c7,c10,c2,c3],44,1⟩
private def a55 : Row := ⟨1,![46,62,45,55],![6,7,8,0],![c7,c3,c10,c2],45,2⟩
private def a56 : Row := ⟨3,![63,47,48,56],![16,17,18,0],![c8,c11,c6,c4],47,1⟩
private def a57 : Row := ⟨3,![48,64,63,57],![16,17,18,0],![c11,c8,c9,c10],48,0⟩
private def a58 : Row := ⟨2,![64,49,65,58],![10,11,12,0],![c9,c11,c4,c5],49,1⟩
private def a59 : Row := ⟨1,![51,65,50,59],![6,7,8,0],![c9,c5,c11,c4],50,2⟩
private def a60 : Row := ⟨3,![52,66,53,60],![16,17,18,0],![c10,c6,c11,c7],52,0⟩
private def a61 : Row := ⟨2,![54,53,67,61],![10,11,12,0],![c10,c7,c6,c11],53,1⟩
private def a62 : Row := ⟨1,![67,55,54,62],![6,7,8,0],![c7,c10,c3,c2],54,2⟩
private def a63 : Row := ⟨3,![56,68,57,63],![16,17,18,0],![c11,c8,c10,c9],56,0⟩
private def a64 : Row := ⟨2,![58,57,69,64],![10,11,12,0],![c11,c9,c8,c10],57,1⟩
private def a65 : Row := ⟨1,![69,59,58,65],![6,7,8,0],![c9,c11,c5,c4],58,2⟩
private def a66 : Row := ⟨2,![68,60,70,66],![10,11,12,0],![c10,c11,c6,c7],60,1⟩
private def a67 : Row := ⟨1,![62,70,61,67],![6,7,8,0],![c10,c7,c11,c6],61,2⟩
private def a68 : Row := ⟨2,![66,63,71,68],![10,11,12,0],![c11,c10,c8,c9],63,1⟩
private def a69 : Row := ⟨1,![65,71,64,69],![6,7,8,0],![c11,c9,c10,c8],64,2⟩
private def a70 : Row := ⟨1,![71,67,66,70],![6,7,8,0],![c10,c11,c7,c6],66,2⟩
private def a71 : Row := ⟨1,![70,69,68,71],![6,7,8,0],![c11,c10,c9,c8],68,2⟩

private def row (t : Fin 72) : Row := (if t.val < 36 then (if t.val < 18 then (if t.val < 9 then (if t.val < 4 then (if t.val < 2 then (if t.val < 1 then a0 else a1) else (if t.val < 3 then a2 else a3)) else (if t.val < 6 then (if t.val < 5 then a4 else a5) else (if t.val < 7 then a6 else (if t.val < 8 then a7 else a8)))) else (if t.val < 13 then (if t.val < 11 then (if t.val < 10 then a9 else a10) else (if t.val < 12 then a11 else a12)) else (if t.val < 15 then (if t.val < 14 then a13 else a14) else (if t.val < 16 then a15 else (if t.val < 17 then a16 else a17))))) else (if t.val < 27 then (if t.val < 22 then (if t.val < 20 then (if t.val < 19 then a18 else a19) else (if t.val < 21 then a20 else a21)) else (if t.val < 24 then (if t.val < 23 then a22 else a23) else (if t.val < 25 then a24 else (if t.val < 26 then a25 else a26)))) else (if t.val < 31 then (if t.val < 29 then (if t.val < 28 then a27 else a28) else (if t.val < 30 then a29 else a30)) else (if t.val < 33 then (if t.val < 32 then a31 else a32) else (if t.val < 34 then a33 else (if t.val < 35 then a34 else a35)))))) else (if t.val < 54 then (if t.val < 45 then (if t.val < 40 then (if t.val < 38 then (if t.val < 37 then a36 else a37) else (if t.val < 39 then a38 else a39)) else (if t.val < 42 then (if t.val < 41 then a40 else a41) else (if t.val < 43 then a42 else (if t.val < 44 then a43 else a44)))) else (if t.val < 49 then (if t.val < 47 then (if t.val < 46 then a45 else a46) else (if t.val < 48 then a47 else a48)) else (if t.val < 51 then (if t.val < 50 then a49 else a50) else (if t.val < 52 then a51 else (if t.val < 53 then a52 else a53))))) else (if t.val < 63 then (if t.val < 58 then (if t.val < 56 then (if t.val < 55 then a54 else a55) else (if t.val < 57 then a56 else a57)) else (if t.val < 60 then (if t.val < 59 then a58 else a59) else (if t.val < 61 then a60 else (if t.val < 62 then a61 else a62)))) else (if t.val < 67 then (if t.val < 65 then (if t.val < 64 then a63 else a64) else (if t.val < 66 then a65 else a66)) else (if t.val < 69 then (if t.val < 68 then a67 else a68) else (if t.val < 70 then a69 else (if t.val < 71 then a70 else a71)))))))

def atlas : Atlas (Fin 72) where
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
end SquareHex.MixedMoves.MixedFan40T10
#print axioms SquareHex.MixedMoves.MixedFan40T10.checked
