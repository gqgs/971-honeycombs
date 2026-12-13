import MixedTemplateTransport
import MixedCertificateBlocks

namespace SquareHex.MixedMoves.MixedFan40T01
open Template
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

private def c0 : Col := ![(20,0),(0,0),(0,0),(0,0)]
private def c1 : Col := ![(0,0),(20,0),(0,0),(0,0)]
private def c2 : Col := ![(0,0),(0,0),(20,0),(0,0)]
private def c3 : Col := ![(0,0),(0,0),(0,0),(20,0)]
private def c4 : Col := ![(42,2),(-7,3),(3,3),(-12,-2)]
private def c5 : Col := ![(42,2),(3,3),(-12,-2),(-7,3)]
private def c6 : Col := ![(42,2),(-12,-2),(-7,3),(3,3)]
private def c7 : Col := ![(28,8),(12,2),(7,-3),(-3,-3)]
private def c8 : Col := ![(28,8),(-3,-3),(12,2),(7,-3)]
private def c9 : Col := ![(28,8),(7,-3),(-3,-3),(12,2)]
private def c10 : Col := ![(70,10),(0,0),(0,0),(-20,0)]
private def c11 : Col := ![(70,10),(0,0),(-20,0),(0,0)]
private def c12 : Col := ![(70,10),(-20,0),(0,0),(0,0)]

private structure Row where
  tag : I4
  next : I4 → Fin 120
  code : I4 → Fin 22
  matrix : Mat
  parent : Fin 120
  color : I4

private def a0 : Row := ⟨0,![0,1,2,3],![0,1,2,4],![c0,c1,c2,c3],0,0⟩
private def a1 : Row := ⟨0,![1,0,4,5],![0,1,2,5],![c0,c2,c1,c3],0,1⟩
private def a2 : Row := ⟨0,![2,6,0,7],![0,1,2,5],![c0,c1,c3,c2],0,2⟩
private def a3 : Row := ⟨2,![3,5,8,0],![0,11,12,13],![c0,c1,c2,c4],0,3⟩
private def a4 : Row := ⟨0,![4,9,1,10],![0,1,2,4],![c0,c2,c3,c1],1,2⟩
private def a5 : Row := ⟨3,![5,3,11,1],![0,17,18,19],![c0,c2,c1,c4],1,3⟩
private def a6 : Row := ⟨0,![6,2,9,12],![0,1,2,4],![c0,c3,c1,c2],2,1⟩
private def a7 : Row := ⟨3,![7,12,13,2],![0,17,18,19],![c0,c1,c3,c5],2,3⟩
private def a8 : Row := ⟨1,![8,14,3,15],![0,7,8,9],![c0,c1,c4,c2],3,2⟩
private def a9 : Row := ⟨0,![9,4,6,16],![0,1,2,5],![c0,c3,c2,c1],4,1⟩
private def a10 : Row := ⟨2,![10,16,17,4],![0,11,12,13],![c0,c2,c3,c6],4,3⟩
private def a11 : Row := ⟨3,![11,18,5,19],![0,17,18,19],![c0,c2,c4,c1],5,2⟩
private def a12 : Row := ⟨2,![12,7,20,6],![0,11,12,13],![c0,c3,c1,c5],6,3⟩
private def a13 : Row := ⟨3,![13,21,7,22],![0,17,18,19],![c0,c1,c5,c3],7,2⟩
private def a14 : Row := ⟨1,![14,8,18,23],![0,7,8,9],![c0,c4,c1,c2],8,1⟩
private def a15 : Row := ⟨1,![15,23,24,8],![0,7,8,9],![c0,c1,c4,c7],8,3⟩
private def a16 : Row := ⟨3,![16,10,25,9],![0,17,18,19],![c0,c3,c2,c6],9,3⟩
private def a17 : Row := ⟨1,![17,26,10,27],![0,7,8,9],![c0,c2,c6,c3],10,2⟩
private def a18 : Row := ⟨2,![18,11,14,28],![0,11,12,13],![c0,c4,c2,c1],11,1⟩
private def a19 : Row := ⟨0,![19,28,29,11],![0,1,2,5],![c0,c2,c4,c8],11,3⟩
private def a20 : Row := ⟨1,![20,30,12,31],![0,7,8,9],![c0,c3,c5,c1],12,2⟩
private def a21 : Row := ⟨2,![21,13,30,32],![0,11,12,13],![c0,c5,c1,c3],13,1⟩
private def a22 : Row := ⟨0,![22,32,33,13],![0,1,2,5],![c0,c1,c5,c7],13,3⟩
private def a23 : Row := ⟨1,![23,15,34,14],![0,7,8,9],![c0,c4,c1,c7],14,3⟩
private def a24 : Row := ⟨2,![24,35,15,33],![0,11,12,13],![c0,c1,c7,c4],15,2⟩
private def a25 : Row := ⟨3,![25,36,16,37],![0,17,18,19],![c0,c3,c6,c2],16,2⟩
private def a26 : Row := ⟨1,![26,17,36,38],![0,7,8,9],![c0,c6,c2,c3],17,1⟩
private def a27 : Row := ⟨1,![27,38,39,17],![0,7,8,9],![c0,c2,c6,c8],17,3⟩
private def a28 : Row := ⟨0,![28,19,40,18],![0,1,2,4],![c0,c4,c2,c8],18,3⟩
private def a29 : Row := ⟨0,![29,41,19,39],![0,1,2,4],![c0,c2,c8,c4],19,2⟩
private def a30 : Row := ⟨1,![30,20,21,42],![0,7,8,9],![c0,c5,c3,c1],20,1⟩
private def a31 : Row := ⟨1,![31,42,43,20],![0,7,8,9],![c0,c3,c5,c9],20,3⟩
private def a32 : Row := ⟨0,![32,22,44,21],![0,1,2,4],![c0,c5,c1,c7],21,3⟩
private def a33 : Row := ⟨0,![33,45,22,24],![0,1,2,4],![c0,c1,c7,c5],22,2⟩
private def a34 : Row := ⟨2,![34,46,23,47],![0,11,12,13],![c0,c4,c7,c1],23,2⟩
private def a35 : Row := ⟨3,![35,24,46,45],![0,17,18,19],![c0,c7,c1,c4],24,1⟩
private def a36 : Row := ⟨2,![36,25,26,48],![0,11,12,13],![c0,c6,c3,c2],25,1⟩
private def a37 : Row := ⟨0,![37,48,49,25],![0,1,2,5],![c0,c3,c6,c9],25,3⟩
private def a38 : Row := ⟨1,![38,27,50,26],![0,7,8,9],![c0,c6,c2,c8],26,3⟩
private def a39 : Row := ⟨2,![39,51,27,29],![0,11,12,13],![c0,c2,c8,c6],27,2⟩
private def a40 : Row := ⟨0,![40,52,28,53],![0,1,2,5],![c0,c4,c8,c2],28,2⟩
private def a41 : Row := ⟨0,![41,29,52,51],![0,1,2,5],![c0,c8,c2,c4],29,1⟩
private def a42 : Row := ⟨1,![42,31,54,30],![0,7,8,9],![c0,c5,c3,c9],30,3⟩
private def a43 : Row := ⟨2,![43,55,31,49],![0,11,12,13],![c0,c3,c9,c5],31,2⟩
private def a44 : Row := ⟨0,![44,56,32,57],![0,1,2,5],![c0,c5,c7,c1],32,2⟩
private def a45 : Row := ⟨0,![45,33,56,35],![0,1,2,5],![c0,c7,c1,c5],33,1⟩
private def a46 : Row := ⟨3,![46,34,35,58],![0,17,18,19],![c0,c7,c4,c1],34,1⟩
private def a47 : Row := ⟨0,![47,58,59,34],![0,1,2,4],![c0,c4,c7,c10],34,3⟩
private def a48 : Row := ⟨0,![48,37,60,36],![0,1,2,4],![c0,c6,c3,c9],36,3⟩
private def a49 : Row := ⟨0,![49,61,37,43],![0,1,2,4],![c0,c3,c9,c6],37,2⟩
private def a50 : Row := ⟨2,![50,62,38,63],![0,11,12,13],![c0,c6,c8,c2],38,2⟩
private def a51 : Row := ⟨3,![51,39,62,41],![0,17,18,19],![c0,c8,c2,c6],39,1⟩
private def a52 : Row := ⟨0,![52,40,41,64],![0,1,2,4],![c0,c8,c4,c2],40,1⟩
private def a53 : Row := ⟨3,![53,64,65,40],![0,17,18,19],![c0,c4,c8,c10],40,3⟩
private def a54 : Row := ⟨2,![54,66,42,67],![0,11,12,13],![c0,c5,c9,c3],42,2⟩
private def a55 : Row := ⟨3,![55,43,66,61],![0,17,18,19],![c0,c9,c3,c5],43,1⟩
private def a56 : Row := ⟨0,![56,44,45,68],![0,1,2,4],![c0,c7,c5,c1],44,1⟩
private def a57 : Row := ⟨3,![57,68,69,44],![0,17,18,19],![c0,c5,c7,c11],44,3⟩
private def a58 : Row := ⟨0,![58,47,70,46],![0,1,2,5],![c0,c7,c4,c10],46,3⟩
private def a59 : Row := ⟨0,![59,71,47,65],![0,1,2,5],![c0,c4,c10,c7],47,2⟩
private def a60 : Row := ⟨0,![60,72,48,73],![0,1,2,5],![c0,c6,c9,c3],48,2⟩
private def a61 : Row := ⟨0,![61,49,72,55],![0,1,2,5],![c0,c9,c3,c6],49,1⟩
private def a62 : Row := ⟨3,![62,50,51,74],![0,17,18,19],![c0,c8,c6,c2],50,1⟩
private def a63 : Row := ⟨0,![63,74,75,50],![0,1,2,4],![c0,c6,c8,c12],50,3⟩
private def a64 : Row := ⟨2,![64,53,76,52],![0,11,12,13],![c0,c8,c4,c10],52,3⟩
private def a65 : Row := ⟨3,![65,77,53,59],![0,17,18,19],![c0,c4,c10,c8],53,2⟩
private def a66 : Row := ⟨3,![66,54,55,78],![0,17,18,19],![c0,c9,c5,c3],54,1⟩
private def a67 : Row := ⟨0,![67,78,79,54],![0,1,2,4],![c0,c5,c9,c11],54,3⟩
private def a68 : Row := ⟨2,![68,57,80,56],![0,11,12,13],![c0,c7,c5,c11],56,3⟩
private def a69 : Row := ⟨3,![69,81,57,79],![0,17,18,19],![c0,c5,c11,c7],57,2⟩
private def a70 : Row := ⟨0,![70,82,58,83],![0,1,2,4],![c0,c7,c10,c4],58,2⟩
private def a71 : Row := ⟨0,![71,59,82,77],![0,1,2,4],![c0,c10,c4,c7],59,1⟩
private def a72 : Row := ⟨0,![72,60,61,84],![0,1,2,4],![c0,c9,c6,c3],60,1⟩
private def a73 : Row := ⟨3,![73,84,85,60],![0,17,18,19],![c0,c6,c9,c12],60,3⟩
private def a74 : Row := ⟨0,![74,63,86,62],![0,1,2,5],![c0,c8,c6,c12],62,3⟩
private def a75 : Row := ⟨0,![75,87,63,85],![0,1,2,5],![c0,c6,c12,c8],63,2⟩
private def a76 : Row := ⟨1,![76,88,64,89],![0,7,8,9],![c0,c8,c10,c4],64,2⟩
private def a77 : Row := ⟨2,![77,65,88,71],![0,11,12,13],![c0,c10,c4,c8],65,1⟩
private def a78 : Row := ⟨0,![78,67,90,66],![0,1,2,5],![c0,c9,c5,c11],66,3⟩
private def a79 : Row := ⟨0,![79,91,67,69],![0,1,2,5],![c0,c5,c11,c9],67,2⟩
private def a80 : Row := ⟨1,![80,92,68,93],![0,7,8,9],![c0,c7,c11,c5],68,2⟩
private def a81 : Row := ⟨2,![81,69,92,91],![0,11,12,13],![c0,c11,c5,c7],69,1⟩
private def a82 : Row := ⟨0,![82,70,71,94],![0,1,2,5],![c0,c10,c7,c4],70,1⟩
private def a83 : Row := ⟨2,![83,94,93,70],![0,11,12,13],![c0,c7,c10,c11],70,3⟩
private def a84 : Row := ⟨2,![84,73,95,72],![0,11,12,13],![c0,c9,c6,c12],72,3⟩
private def a85 : Row := ⟨3,![85,96,73,75],![0,17,18,19],![c0,c6,c12,c9],73,2⟩
private def a86 : Row := ⟨0,![86,97,74,98],![0,1,2,4],![c0,c8,c12,c6],74,2⟩
private def a87 : Row := ⟨0,![87,75,97,96],![0,1,2,4],![c0,c12,c6,c8],75,1⟩
private def a88 : Row := ⟨1,![88,76,77,99],![0,7,8,9],![c0,c10,c8,c4],76,1⟩
private def a89 : Row := ⟨1,![89,99,98,76],![0,7,8,9],![c0,c8,c10,c12],76,3⟩
private def a90 : Row := ⟨0,![90,100,78,101],![0,1,2,4],![c0,c9,c11,c5],78,2⟩
private def a91 : Row := ⟨0,![91,79,100,81],![0,1,2,4],![c0,c11,c5,c9],79,1⟩
private def a92 : Row := ⟨1,![92,80,81,102],![0,7,8,9],![c0,c11,c7,c5],80,1⟩
private def a93 : Row := ⟨1,![93,102,83,80],![0,7,8,9],![c0,c7,c11,c10],80,3⟩
private def a94 : Row := ⟨3,![94,83,103,82],![0,17,18,19],![c0,c10,c7,c11],82,3⟩
private def a95 : Row := ⟨1,![95,104,84,105],![0,7,8,9],![c0,c9,c12,c6],84,2⟩
private def a96 : Row := ⟨2,![96,85,104,87],![0,11,12,13],![c0,c12,c6,c9],85,1⟩
private def a97 : Row := ⟨0,![97,86,87,106],![0,1,2,5],![c0,c12,c8,c6],86,1⟩
private def a98 : Row := ⟨2,![98,106,89,86],![0,11,12,13],![c0,c8,c12,c10],86,3⟩
private def a99 : Row := ⟨1,![99,89,107,88],![0,7,8,9],![c0,c10,c8,c12],88,3⟩
private def a100 : Row := ⟨0,![100,90,91,108],![0,1,2,5],![c0,c11,c9,c5],90,1⟩
private def a101 : Row := ⟨2,![101,108,105,90],![0,11,12,13],![c0,c9,c11,c12],90,3⟩
private def a102 : Row := ⟨1,![102,93,109,92],![0,7,8,9],![c0,c11,c7,c10],92,3⟩
private def a103 : Row := ⟨3,![103,109,94,110],![0,17,18,19],![c0,c10,c11,c7],94,2⟩
private def a104 : Row := ⟨1,![104,95,96,111],![0,7,8,9],![c0,c12,c9,c6],95,1⟩
private def a105 : Row := ⟨1,![105,111,101,95],![0,7,8,9],![c0,c9,c12,c11],95,3⟩
private def a106 : Row := ⟨3,![106,98,112,97],![0,17,18,19],![c0,c12,c8,c10],97,3⟩
private def a107 : Row := ⟨2,![107,112,99,113],![0,11,12,13],![c0,c10,c12,c8],99,2⟩
private def a108 : Row := ⟨3,![108,101,114,100],![0,17,18,19],![c0,c11,c9,c12],100,3⟩
private def a109 : Row := ⟨2,![109,103,102,115],![0,11,12,13],![c0,c11,c10,c7],102,2⟩
private def a110 : Row := ⟨0,![110,115,113,103],![0,1,2,5],![c0,c10,c11,c12],103,3⟩
private def a111 : Row := ⟨1,![111,105,116,104],![0,7,8,9],![c0,c12,c9,c11],104,3⟩
private def a112 : Row := ⟨3,![112,107,106,117],![0,17,18,19],![c0,c12,c10,c8],106,2⟩
private def a113 : Row := ⟨0,![113,117,110,107],![0,1,2,4],![c0,c10,c12,c11],107,3⟩
private def a114 : Row := ⟨3,![114,116,108,118],![0,17,18,19],![c0,c11,c12,c9],108,2⟩
private def a115 : Row := ⟨0,![115,110,118,109],![0,1,2,4],![c0,c11,c10,c12],109,3⟩
private def a116 : Row := ⟨2,![116,114,111,119],![0,11,12,13],![c0,c12,c11,c9],111,2⟩
private def a117 : Row := ⟨0,![117,113,119,112],![0,1,2,5],![c0,c12,c10,c11],112,3⟩
private def a118 : Row := ⟨0,![118,119,115,114],![0,1,2,5],![c0,c11,c12,c10],114,3⟩
private def a119 : Row := ⟨0,![119,118,117,116],![0,1,2,4],![c0,c12,c11,c10],116,3⟩

private def row (t : Fin 120) : Row := (if t.val < 60 then (if t.val < 30 then (if t.val < 15 then (if t.val < 7 then (if t.val < 3 then (if t.val < 1 then a0 else (if t.val < 2 then a1 else a2)) else (if t.val < 5 then (if t.val < 4 then a3 else a4) else (if t.val < 6 then a5 else a6))) else (if t.val < 11 then (if t.val < 9 then (if t.val < 8 then a7 else a8) else (if t.val < 10 then a9 else a10)) else (if t.val < 13 then (if t.val < 12 then a11 else a12) else (if t.val < 14 then a13 else a14)))) else (if t.val < 22 then (if t.val < 18 then (if t.val < 16 then a15 else (if t.val < 17 then a16 else a17)) else (if t.val < 20 then (if t.val < 19 then a18 else a19) else (if t.val < 21 then a20 else a21))) else (if t.val < 26 then (if t.val < 24 then (if t.val < 23 then a22 else a23) else (if t.val < 25 then a24 else a25)) else (if t.val < 28 then (if t.val < 27 then a26 else a27) else (if t.val < 29 then a28 else a29))))) else (if t.val < 45 then (if t.val < 37 then (if t.val < 33 then (if t.val < 31 then a30 else (if t.val < 32 then a31 else a32)) else (if t.val < 35 then (if t.val < 34 then a33 else a34) else (if t.val < 36 then a35 else a36))) else (if t.val < 41 then (if t.val < 39 then (if t.val < 38 then a37 else a38) else (if t.val < 40 then a39 else a40)) else (if t.val < 43 then (if t.val < 42 then a41 else a42) else (if t.val < 44 then a43 else a44)))) else (if t.val < 52 then (if t.val < 48 then (if t.val < 46 then a45 else (if t.val < 47 then a46 else a47)) else (if t.val < 50 then (if t.val < 49 then a48 else a49) else (if t.val < 51 then a50 else a51))) else (if t.val < 56 then (if t.val < 54 then (if t.val < 53 then a52 else a53) else (if t.val < 55 then a54 else a55)) else (if t.val < 58 then (if t.val < 57 then a56 else a57) else (if t.val < 59 then a58 else a59)))))) else (if t.val < 90 then (if t.val < 75 then (if t.val < 67 then (if t.val < 63 then (if t.val < 61 then a60 else (if t.val < 62 then a61 else a62)) else (if t.val < 65 then (if t.val < 64 then a63 else a64) else (if t.val < 66 then a65 else a66))) else (if t.val < 71 then (if t.val < 69 then (if t.val < 68 then a67 else a68) else (if t.val < 70 then a69 else a70)) else (if t.val < 73 then (if t.val < 72 then a71 else a72) else (if t.val < 74 then a73 else a74)))) else (if t.val < 82 then (if t.val < 78 then (if t.val < 76 then a75 else (if t.val < 77 then a76 else a77)) else (if t.val < 80 then (if t.val < 79 then a78 else a79) else (if t.val < 81 then a80 else a81))) else (if t.val < 86 then (if t.val < 84 then (if t.val < 83 then a82 else a83) else (if t.val < 85 then a84 else a85)) else (if t.val < 88 then (if t.val < 87 then a86 else a87) else (if t.val < 89 then a88 else a89))))) else (if t.val < 105 then (if t.val < 97 then (if t.val < 93 then (if t.val < 91 then a90 else (if t.val < 92 then a91 else a92)) else (if t.val < 95 then (if t.val < 94 then a93 else a94) else (if t.val < 96 then a95 else a96))) else (if t.val < 101 then (if t.val < 99 then (if t.val < 98 then a97 else a98) else (if t.val < 100 then a99 else a100)) else (if t.val < 103 then (if t.val < 102 then a101 else a102) else (if t.val < 104 then a103 else a104)))) else (if t.val < 112 then (if t.val < 108 then (if t.val < 106 then a105 else (if t.val < 107 then a106 else a107)) else (if t.val < 110 then (if t.val < 109 then a108 else a109) else (if t.val < 111 then a110 else a111))) else (if t.val < 116 then (if t.val < 114 then (if t.val < 113 then a112 else a113) else (if t.val < 115 then a114 else a115)) else (if t.val < 118 then (if t.val < 117 then a116 else a117) else (if t.val < 119 then a118 else a119)))))))

def atlas : Atlas (Fin 120) where
  root := 0
  omitted := 0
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
end SquareHex.MixedMoves.MixedFan40T01
#print axioms SquareHex.MixedMoves.MixedFan40T01.checked
