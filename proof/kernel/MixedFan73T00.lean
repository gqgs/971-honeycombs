import MixedTemplateTransport
import MixedCertificateBlocks

namespace SquareHex.MixedMoves.MixedFan73T00
open Template
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

private def c0 : Col := ![(24,0),(0,0),(0,0),(0,0)]
private def c1 : Col := ![(0,0),(24,0),(0,0),(0,0)]
private def c2 : Col := ![(0,0),(0,0),(24,0),(0,0)]
private def c3 : Col := ![(0,0),(0,0),(0,0),(24,0)]
private def c4 : Col := ![(48,0),(3,3),(3,3),(-24,0)]
private def c5 : Col := ![(48,0),(3,3),(-24,0),(3,3)]
private def c6 : Col := ![(48,0),(-24,0),(3,3),(3,3)]
private def c7 : Col := ![(39,9),(21,3),(3,-3),(3,-3)]
private def c8 : Col := ![(39,9),(3,-3),(21,3),(3,-3)]
private def c9 : Col := ![(39,9),(3,-3),(3,-3),(21,3)]
private def c10 : Col := ![(84,12),(18,2),(-6,2),(-12,-4)]
private def c11 : Col := ![(84,12),(-6,2),(18,2),(-12,-4)]
private def c12 : Col := ![(84,12),(18,2),(-12,-4),(-6,2)]
private def c13 : Col := ![(84,12),(-12,-4),(18,2),(-6,2)]
private def c14 : Col := ![(84,12),(-6,2),(-12,-4),(18,2)]
private def c15 : Col := ![(84,12),(-12,-4),(-6,2),(18,2)]
private def c16 : Col := ![(129,15),(3,5),(-15,-1),(-15,-1)]
private def c17 : Col := ![(129,15),(-15,-1),(3,5),(-15,-1)]
private def c18 : Col := ![(129,15),(-15,-1),(-15,-1),(3,5)]
private def c19 : Col := ![(120,24),(15,-1),(15,-1),(-12,-4)]
private def c20 : Col := ![(120,24),(15,-1),(-12,-4),(15,-1)]
private def c21 : Col := ![(120,24),(-12,-4),(15,-1),(15,-1)]
private def c22 : Col := ![(168,24),(8,0),(-16,0),(-16,0)]
private def c23 : Col := ![(168,24),(-16,0),(8,0),(-16,0)]
private def c24 : Col := ![(168,24),(-16,0),(-16,0),(8,0)]

private structure Row where
  tag : I4
  next : I4 → Fin 264
  code : I4 → Fin 22
  matrix : Mat
  parent : Fin 264
  color : I4

private def a0 : Row := ⟨0,![0,1,2,3],![0,1,2,3],![c0,c1,c2,c3],0,0⟩
private def a1 : Row := ⟨0,![1,0,4,5],![0,1,2,3],![c0,c2,c1,c3],0,1⟩
private def a2 : Row := ⟨0,![2,6,0,7],![0,1,2,3],![c0,c1,c3,c2],0,2⟩
private def a3 : Row := ⟨0,![3,5,8,0],![0,1,2,3],![c0,c1,c2,c4],0,3⟩
private def a4 : Row := ⟨0,![4,9,1,10],![0,1,2,3],![c0,c2,c3,c1],1,2⟩
private def a5 : Row := ⟨0,![5,3,11,1],![0,1,2,3],![c0,c2,c1,c4],1,3⟩
private def a6 : Row := ⟨0,![6,2,9,12],![0,1,2,3],![c0,c3,c1,c2],2,1⟩
private def a7 : Row := ⟨0,![7,12,13,2],![0,1,2,3],![c0,c1,c3,c5],2,3⟩
private def a8 : Row := ⟨0,![8,14,3,15],![0,1,2,5],![c0,c1,c4,c2],3,2⟩
private def a9 : Row := ⟨0,![9,4,6,16],![0,1,2,3],![c0,c3,c2,c1],4,1⟩
private def a10 : Row := ⟨0,![10,16,17,4],![0,1,2,3],![c0,c2,c3,c6],4,3⟩
private def a11 : Row := ⟨0,![11,18,5,19],![0,1,2,5],![c0,c2,c4,c1],5,2⟩
private def a12 : Row := ⟨0,![12,7,20,6],![0,1,2,3],![c0,c3,c1,c5],6,3⟩
private def a13 : Row := ⟨0,![13,21,7,22],![0,1,2,5],![c0,c1,c5,c3],7,2⟩
private def a14 : Row := ⟨0,![14,8,18,23],![0,1,2,4],![c0,c4,c1,c2],8,1⟩
private def a15 : Row := ⟨3,![15,23,24,8],![0,17,18,19],![c0,c1,c4,c7],8,3⟩
private def a16 : Row := ⟨0,![16,10,25,9],![0,1,2,3],![c0,c3,c2,c6],9,3⟩
private def a17 : Row := ⟨0,![17,26,10,27],![0,1,2,5],![c0,c2,c6,c3],10,2⟩
private def a18 : Row := ⟨0,![18,11,14,28],![0,1,2,4],![c0,c4,c2,c1],11,1⟩
private def a19 : Row := ⟨3,![19,28,29,11],![0,17,18,19],![c0,c2,c4,c8],11,3⟩
private def a20 : Row := ⟨0,![20,30,12,31],![0,1,2,5],![c0,c3,c5,c1],12,2⟩
private def a21 : Row := ⟨0,![21,13,30,32],![0,1,2,4],![c0,c5,c1,c3],13,1⟩
private def a22 : Row := ⟨3,![22,32,33,13],![0,17,18,19],![c0,c1,c5,c7],13,3⟩
private def a23 : Row := ⟨2,![23,15,34,14],![0,11,12,13],![c0,c4,c1,c7],14,3⟩
private def a24 : Row := ⟨3,![24,35,15,33],![0,17,18,21],![c0,c1,c7,c4],15,2⟩
private def a25 : Row := ⟨0,![25,36,16,37],![0,1,2,5],![c0,c3,c6,c2],16,2⟩
private def a26 : Row := ⟨0,![26,17,36,38],![0,1,2,4],![c0,c6,c2,c3],17,1⟩
private def a27 : Row := ⟨3,![27,38,39,17],![0,17,18,19],![c0,c2,c6,c8],17,3⟩
private def a28 : Row := ⟨2,![28,19,40,18],![0,11,12,13],![c0,c4,c2,c8],18,3⟩
private def a29 : Row := ⟨3,![29,41,19,39],![0,17,18,21],![c0,c2,c8,c4],19,2⟩
private def a30 : Row := ⟨0,![30,20,21,42],![0,1,2,4],![c0,c5,c3,c1],20,1⟩
private def a31 : Row := ⟨3,![31,42,43,20],![0,17,18,19],![c0,c3,c5,c9],20,3⟩
private def a32 : Row := ⟨2,![32,22,44,21],![0,11,12,13],![c0,c5,c1,c7],21,3⟩
private def a33 : Row := ⟨3,![33,45,22,24],![0,17,18,21],![c0,c1,c7,c5],22,2⟩
private def a34 : Row := ⟨1,![34,46,23,47],![0,7,8,9],![c0,c4,c7,c1],23,2⟩
private def a35 : Row := ⟨2,![35,24,46,45],![0,11,12,14],![c0,c7,c1,c4],24,1⟩
private def a36 : Row := ⟨0,![36,25,26,48],![0,1,2,4],![c0,c6,c3,c2],25,1⟩
private def a37 : Row := ⟨3,![37,48,49,25],![0,17,18,19],![c0,c3,c6,c9],25,3⟩
private def a38 : Row := ⟨2,![38,27,50,26],![0,11,12,13],![c0,c6,c2,c8],26,3⟩
private def a39 : Row := ⟨3,![39,51,27,29],![0,17,18,21],![c0,c2,c8,c6],27,2⟩
private def a40 : Row := ⟨1,![40,52,28,53],![0,7,8,9],![c0,c4,c8,c2],28,2⟩
private def a41 : Row := ⟨2,![41,29,52,51],![0,11,12,14],![c0,c8,c2,c4],29,1⟩
private def a42 : Row := ⟨2,![42,31,54,30],![0,11,12,13],![c0,c5,c3,c9],30,3⟩
private def a43 : Row := ⟨3,![43,55,31,49],![0,17,18,21],![c0,c3,c9,c5],31,2⟩
private def a44 : Row := ⟨1,![44,56,32,57],![0,7,8,9],![c0,c5,c7,c1],32,2⟩
private def a45 : Row := ⟨2,![45,33,56,35],![0,11,12,14],![c0,c7,c1,c5],33,1⟩
private def a46 : Row := ⟨1,![46,34,35,58],![0,7,8,9],![c0,c7,c4,c1],34,1⟩
private def a47 : Row := ⟨1,![47,58,59,34],![0,7,8,9],![c0,c4,c7,c10],34,3⟩
private def a48 : Row := ⟨2,![48,37,60,36],![0,11,12,13],![c0,c6,c3,c9],36,3⟩
private def a49 : Row := ⟨3,![49,61,37,43],![0,17,18,21],![c0,c3,c9,c6],37,2⟩
private def a50 : Row := ⟨1,![50,62,38,63],![0,7,8,9],![c0,c6,c8,c2],38,2⟩
private def a51 : Row := ⟨2,![51,39,62,41],![0,11,12,14],![c0,c8,c2,c6],39,1⟩
private def a52 : Row := ⟨1,![52,40,41,64],![0,7,8,9],![c0,c8,c4,c2],40,1⟩
private def a53 : Row := ⟨1,![53,64,65,40],![0,7,8,9],![c0,c4,c8,c11],40,3⟩
private def a54 : Row := ⟨1,![54,66,42,67],![0,7,8,9],![c0,c5,c9,c3],42,2⟩
private def a55 : Row := ⟨2,![55,43,66,61],![0,11,12,14],![c0,c9,c3,c5],43,1⟩
private def a56 : Row := ⟨1,![56,44,45,68],![0,7,8,9],![c0,c7,c5,c1],44,1⟩
private def a57 : Row := ⟨1,![57,68,69,44],![0,7,8,9],![c0,c5,c7,c12],44,3⟩
private def a58 : Row := ⟨1,![58,47,70,46],![0,7,8,9],![c0,c7,c4,c10],46,3⟩
private def a59 : Row := ⟨2,![59,71,47,72],![0,11,12,13],![c0,c4,c10,c7],47,2⟩
private def a60 : Row := ⟨1,![60,73,48,74],![0,7,8,9],![c0,c6,c9,c3],48,2⟩
private def a61 : Row := ⟨2,![61,49,73,55],![0,11,12,14],![c0,c9,c3,c6],49,1⟩
private def a62 : Row := ⟨1,![62,50,51,75],![0,7,8,9],![c0,c8,c6,c2],50,1⟩
private def a63 : Row := ⟨1,![63,75,76,50],![0,7,8,9],![c0,c6,c8,c13],50,3⟩
private def a64 : Row := ⟨1,![64,53,77,52],![0,7,8,9],![c0,c8,c4,c11],52,3⟩
private def a65 : Row := ⟨2,![65,78,53,79],![0,11,12,13],![c0,c4,c11,c8],53,2⟩
private def a66 : Row := ⟨1,![66,54,55,80],![0,7,8,9],![c0,c9,c5,c3],54,1⟩
private def a67 : Row := ⟨1,![67,80,81,54],![0,7,8,9],![c0,c5,c9,c14],54,3⟩
private def a68 : Row := ⟨1,![68,57,82,56],![0,7,8,9],![c0,c7,c5,c12],56,3⟩
private def a69 : Row := ⟨2,![69,83,57,84],![0,11,12,13],![c0,c5,c12,c7],57,2⟩
private def a70 : Row := ⟨2,![70,85,58,86],![0,11,12,13],![c0,c7,c10,c4],58,2⟩
private def a71 : Row := ⟨3,![71,59,85,87],![0,17,18,19],![c0,c10,c4,c7],59,1⟩
private def a72 : Row := ⟨0,![72,87,79,59],![0,1,2,4],![c0,c4,c10,c11],59,3⟩
private def a73 : Row := ⟨1,![73,60,61,88],![0,7,8,9],![c0,c9,c6,c3],60,1⟩
private def a74 : Row := ⟨1,![74,88,89,60],![0,7,8,9],![c0,c6,c9,c15],60,3⟩
private def a75 : Row := ⟨1,![75,63,90,62],![0,7,8,9],![c0,c8,c6,c13],62,3⟩
private def a76 : Row := ⟨2,![76,91,63,92],![0,11,12,13],![c0,c6,c13,c8],63,2⟩
private def a77 : Row := ⟨2,![77,93,64,94],![0,11,12,13],![c0,c8,c11,c4],64,2⟩
private def a78 : Row := ⟨3,![78,65,93,95],![0,17,18,19],![c0,c11,c4,c8],65,1⟩
private def a79 : Row := ⟨0,![79,95,72,65],![0,1,2,4],![c0,c4,c11,c10],65,3⟩
private def a80 : Row := ⟨1,![80,67,96,66],![0,7,8,9],![c0,c9,c5,c14],66,3⟩
private def a81 : Row := ⟨2,![81,97,67,98],![0,11,12,13],![c0,c5,c14,c9],67,2⟩
private def a82 : Row := ⟨2,![82,99,68,100],![0,11,12,13],![c0,c7,c12,c5],68,2⟩
private def a83 : Row := ⟨3,![83,69,99,101],![0,17,18,19],![c0,c12,c5,c7],69,1⟩
private def a84 : Row := ⟨0,![84,101,98,69],![0,1,2,4],![c0,c5,c12,c14],69,3⟩
private def a85 : Row := ⟨3,![85,70,71,102],![0,17,18,19],![c0,c10,c7,c4],70,1⟩
private def a86 : Row := ⟨0,![86,102,103,70],![0,1,2,4],![c0,c7,c10,c16],70,3⟩
private def a87 : Row := ⟨0,![87,72,104,71],![0,1,2,5],![c0,c10,c4,c11],71,3⟩
private def a88 : Row := ⟨1,![88,74,105,73],![0,7,8,9],![c0,c9,c6,c15],73,3⟩
private def a89 : Row := ⟨2,![89,106,74,107],![0,11,12,13],![c0,c6,c15,c9],74,2⟩
private def a90 : Row := ⟨2,![90,108,75,109],![0,11,12,13],![c0,c8,c13,c6],75,2⟩
private def a91 : Row := ⟨3,![91,76,108,110],![0,17,18,19],![c0,c13,c6,c8],76,1⟩
private def a92 : Row := ⟨0,![92,110,107,76],![0,1,2,4],![c0,c6,c13,c15],76,3⟩
private def a93 : Row := ⟨3,![93,77,78,111],![0,17,18,19],![c0,c11,c8,c4],77,1⟩
private def a94 : Row := ⟨0,![94,111,112,77],![0,1,2,4],![c0,c8,c11,c17],77,3⟩
private def a95 : Row := ⟨0,![95,79,113,78],![0,1,2,5],![c0,c11,c4,c10],78,3⟩
private def a96 : Row := ⟨2,![96,114,80,115],![0,11,12,13],![c0,c9,c14,c5],80,2⟩
private def a97 : Row := ⟨3,![97,81,114,116],![0,17,18,19],![c0,c14,c5,c9],81,1⟩
private def a98 : Row := ⟨0,![98,116,84,81],![0,1,2,4],![c0,c5,c14,c12],81,3⟩
private def a99 : Row := ⟨3,![99,82,83,117],![0,17,18,19],![c0,c12,c7,c5],82,1⟩
private def a100 : Row := ⟨0,![100,117,118,82],![0,1,2,4],![c0,c7,c12,c16],82,3⟩
private def a101 : Row := ⟨0,![101,84,119,83],![0,1,2,5],![c0,c12,c5,c14],83,3⟩
private def a102 : Row := ⟨0,![102,86,120,85],![0,1,2,5],![c0,c10,c7,c16],85,3⟩
private def a103 : Row := ⟨0,![103,121,86,118],![0,1,2,3],![c0,c7,c16,c10],86,2⟩
private def a104 : Row := ⟨0,![104,113,87,122],![0,1,2,3],![c0,c10,c11,c4],87,2⟩
private def a105 : Row := ⟨2,![105,123,88,124],![0,11,12,13],![c0,c9,c15,c6],88,2⟩
private def a106 : Row := ⟨3,![106,89,123,125],![0,17,18,19],![c0,c15,c6,c9],89,1⟩
private def a107 : Row := ⟨0,![107,125,92,89],![0,1,2,4],![c0,c6,c15,c13],89,3⟩
private def a108 : Row := ⟨3,![108,90,91,126],![0,17,18,19],![c0,c13,c8,c6],90,1⟩
private def a109 : Row := ⟨0,![109,126,127,90],![0,1,2,4],![c0,c8,c13,c17],90,3⟩
private def a110 : Row := ⟨0,![110,92,128,91],![0,1,2,5],![c0,c13,c6,c15],91,3⟩
private def a111 : Row := ⟨0,![111,94,129,93],![0,1,2,5],![c0,c11,c8,c17],93,3⟩
private def a112 : Row := ⟨0,![112,130,94,127],![0,1,2,3],![c0,c8,c17,c11],94,2⟩
private def a113 : Row := ⟨0,![113,104,95,131],![0,1,2,3],![c0,c11,c10,c4],95,2⟩
private def a114 : Row := ⟨3,![114,96,97,132],![0,17,18,19],![c0,c14,c9,c5],96,1⟩
private def a115 : Row := ⟨0,![115,132,133,96],![0,1,2,4],![c0,c9,c14,c18],96,3⟩
private def a116 : Row := ⟨0,![116,98,134,97],![0,1,2,5],![c0,c14,c5,c12],97,3⟩
private def a117 : Row := ⟨0,![117,100,135,99],![0,1,2,5],![c0,c12,c7,c16],99,3⟩
private def a118 : Row := ⟨0,![118,136,100,103],![0,1,2,3],![c0,c7,c16,c12],100,2⟩
private def a119 : Row := ⟨0,![119,134,101,137],![0,1,2,3],![c0,c12,c14,c5],101,2⟩
private def a120 : Row := ⟨0,![120,138,102,139],![0,1,2,5],![c0,c10,c16,c7],102,2⟩
private def a121 : Row := ⟨0,![121,103,138,136],![0,1,2,3],![c0,c16,c7,c10],103,1⟩
private def a122 : Row := ⟨0,![122,131,140,104],![0,1,2,3],![c0,c10,c11,c19],104,3⟩
private def a123 : Row := ⟨3,![123,105,106,141],![0,17,18,19],![c0,c15,c9,c6],105,1⟩
private def a124 : Row := ⟨0,![124,141,142,105],![0,1,2,4],![c0,c9,c15,c18],105,3⟩
private def a125 : Row := ⟨0,![125,107,143,106],![0,1,2,5],![c0,c15,c6,c13],106,3⟩
private def a126 : Row := ⟨0,![126,109,144,108],![0,1,2,5],![c0,c13,c8,c17],108,3⟩
private def a127 : Row := ⟨0,![127,145,109,112],![0,1,2,3],![c0,c8,c17,c13],109,2⟩
private def a128 : Row := ⟨0,![128,143,110,146],![0,1,2,3],![c0,c13,c15,c6],110,2⟩
private def a129 : Row := ⟨0,![129,147,111,148],![0,1,2,5],![c0,c11,c17,c8],111,2⟩
private def a130 : Row := ⟨0,![130,112,147,145],![0,1,2,3],![c0,c17,c8,c11],112,1⟩
private def a131 : Row := ⟨0,![131,122,149,113],![0,1,2,3],![c0,c11,c10,c19],113,3⟩
private def a132 : Row := ⟨0,![132,115,150,114],![0,1,2,5],![c0,c14,c9,c18],114,3⟩
private def a133 : Row := ⟨0,![133,151,115,142],![0,1,2,3],![c0,c9,c18,c14],115,2⟩
private def a134 : Row := ⟨0,![134,119,116,152],![0,1,2,3],![c0,c14,c12,c5],116,2⟩
private def a135 : Row := ⟨0,![135,153,117,154],![0,1,2,5],![c0,c12,c16,c7],117,2⟩
private def a136 : Row := ⟨0,![136,118,153,121],![0,1,2,3],![c0,c16,c7,c12],118,1⟩
private def a137 : Row := ⟨0,![137,152,155,119],![0,1,2,3],![c0,c12,c14,c20],119,3⟩
private def a138 : Row := ⟨0,![138,120,121,156],![0,1,2,4],![c0,c16,c10,c7],120,1⟩
private def a139 : Row := ⟨3,![139,156,157,120],![0,17,18,19],![c0,c10,c16,c19],120,3⟩
private def a140 : Row := ⟨0,![140,158,122,157],![0,1,2,5],![c0,c10,c19,c11],122,2⟩
private def a141 : Row := ⟨0,![141,124,159,123],![0,1,2,5],![c0,c15,c9,c18],123,3⟩
private def a142 : Row := ⟨0,![142,160,124,133],![0,1,2,3],![c0,c9,c18,c15],124,2⟩
private def a143 : Row := ⟨0,![143,128,125,161],![0,1,2,3],![c0,c15,c13,c6],125,2⟩
private def a144 : Row := ⟨0,![144,162,126,163],![0,1,2,5],![c0,c13,c17,c8],126,2⟩
private def a145 : Row := ⟨0,![145,127,162,130],![0,1,2,3],![c0,c17,c8,c13],127,1⟩
private def a146 : Row := ⟨0,![146,161,164,128],![0,1,2,3],![c0,c13,c15,c21],128,3⟩
private def a147 : Row := ⟨0,![147,129,130,165],![0,1,2,4],![c0,c17,c11,c8],129,1⟩
private def a148 : Row := ⟨3,![148,165,166,129],![0,17,18,19],![c0,c11,c17,c19],129,3⟩
private def a149 : Row := ⟨0,![149,167,131,166],![0,1,2,5],![c0,c11,c19,c10],131,2⟩
private def a150 : Row := ⟨0,![150,168,132,169],![0,1,2,5],![c0,c14,c18,c9],132,2⟩
private def a151 : Row := ⟨0,![151,133,168,160],![0,1,2,3],![c0,c18,c9,c14],133,1⟩
private def a152 : Row := ⟨0,![152,137,170,134],![0,1,2,3],![c0,c14,c12,c20],134,3⟩
private def a153 : Row := ⟨0,![153,135,136,171],![0,1,2,4],![c0,c16,c12,c7],135,1⟩
private def a154 : Row := ⟨3,![154,171,172,135],![0,17,18,19],![c0,c12,c16,c20],135,3⟩
private def a155 : Row := ⟨0,![155,173,137,172],![0,1,2,5],![c0,c12,c20,c14],137,2⟩
private def a156 : Row := ⟨2,![156,139,174,138],![0,11,12,13],![c0,c16,c10,c19],138,3⟩
private def a157 : Row := ⟨3,![157,175,139,140],![0,17,18,19],![c0,c10,c19,c16],139,2⟩
private def a158 : Row := ⟨0,![158,140,167,175],![0,1,2,4],![c0,c19,c10,c11],140,1⟩
private def a159 : Row := ⟨0,![159,176,141,177],![0,1,2,5],![c0,c15,c18,c9],141,2⟩
private def a160 : Row := ⟨0,![160,142,176,151],![0,1,2,3],![c0,c18,c9,c15],142,1⟩
private def a161 : Row := ⟨0,![161,146,178,143],![0,1,2,3],![c0,c15,c13,c21],143,3⟩
private def a162 : Row := ⟨0,![162,144,145,179],![0,1,2,4],![c0,c17,c13,c8],144,1⟩
private def a163 : Row := ⟨3,![163,179,180,144],![0,17,18,19],![c0,c13,c17,c21],144,3⟩
private def a164 : Row := ⟨0,![164,181,146,180],![0,1,2,5],![c0,c13,c21,c15],146,2⟩
private def a165 : Row := ⟨2,![165,148,182,147],![0,11,12,13],![c0,c17,c11,c19],147,3⟩
private def a166 : Row := ⟨3,![166,183,148,149],![0,17,18,19],![c0,c11,c19,c17],148,2⟩
private def a167 : Row := ⟨0,![167,149,158,183],![0,1,2,4],![c0,c19,c11,c10],149,1⟩
private def a168 : Row := ⟨0,![168,150,151,184],![0,1,2,4],![c0,c18,c14,c9],150,1⟩
private def a169 : Row := ⟨3,![169,184,185,150],![0,17,18,19],![c0,c14,c18,c20],150,3⟩
private def a170 : Row := ⟨0,![170,186,152,185],![0,1,2,5],![c0,c14,c20,c12],152,2⟩
private def a171 : Row := ⟨2,![171,154,187,153],![0,11,12,13],![c0,c16,c12,c20],153,3⟩
private def a172 : Row := ⟨3,![172,188,154,155],![0,17,18,19],![c0,c12,c20,c16],154,2⟩
private def a173 : Row := ⟨0,![173,155,186,188],![0,1,2,4],![c0,c20,c12,c14],155,1⟩
private def a174 : Row := ⟨1,![174,189,156,190],![0,7,8,9],![c0,c16,c19,c10],156,2⟩
private def a175 : Row := ⟨2,![175,157,189,158],![0,11,12,13],![c0,c19,c10,c16],157,1⟩
private def a176 : Row := ⟨0,![176,159,160,191],![0,1,2,4],![c0,c18,c15,c9],159,1⟩
private def a177 : Row := ⟨3,![177,191,192,159],![0,17,18,19],![c0,c15,c18,c21],159,3⟩
private def a178 : Row := ⟨0,![178,193,161,192],![0,1,2,5],![c0,c15,c21,c13],161,2⟩
private def a179 : Row := ⟨2,![179,163,194,162],![0,11,12,13],![c0,c17,c13,c21],162,3⟩
private def a180 : Row := ⟨3,![180,195,163,164],![0,17,18,19],![c0,c13,c21,c17],163,2⟩
private def a181 : Row := ⟨0,![181,164,193,195],![0,1,2,4],![c0,c21,c13,c15],164,1⟩
private def a182 : Row := ⟨1,![182,196,165,197],![0,7,8,9],![c0,c17,c19,c11],165,2⟩
private def a183 : Row := ⟨2,![183,166,196,167],![0,11,12,13],![c0,c19,c11,c17],166,1⟩
private def a184 : Row := ⟨2,![184,169,198,168],![0,11,12,13],![c0,c18,c14,c20],168,3⟩
private def a185 : Row := ⟨3,![185,199,169,170],![0,17,18,19],![c0,c14,c20,c18],169,2⟩
private def a186 : Row := ⟨0,![186,170,173,199],![0,1,2,4],![c0,c20,c14,c12],170,1⟩
private def a187 : Row := ⟨1,![187,200,171,201],![0,7,8,9],![c0,c16,c20,c12],171,2⟩
private def a188 : Row := ⟨2,![188,172,200,173],![0,11,12,13],![c0,c20,c12,c16],172,1⟩
private def a189 : Row := ⟨1,![189,174,175,202],![0,7,8,9],![c0,c19,c16,c10],174,1⟩
private def a190 : Row := ⟨1,![190,202,203,174],![0,7,8,9],![c0,c16,c19,c22],174,3⟩
private def a191 : Row := ⟨2,![191,177,204,176],![0,11,12,13],![c0,c18,c15,c21],176,3⟩
private def a192 : Row := ⟨3,![192,205,177,178],![0,17,18,19],![c0,c15,c21,c18],177,2⟩
private def a193 : Row := ⟨0,![193,178,181,205],![0,1,2,4],![c0,c21,c15,c13],178,1⟩
private def a194 : Row := ⟨1,![194,206,179,207],![0,7,8,9],![c0,c17,c21,c13],179,2⟩
private def a195 : Row := ⟨2,![195,180,206,181],![0,11,12,13],![c0,c21,c13,c17],180,1⟩
private def a196 : Row := ⟨1,![196,182,183,208],![0,7,8,9],![c0,c19,c17,c11],182,1⟩
private def a197 : Row := ⟨1,![197,208,209,182],![0,7,8,9],![c0,c17,c19,c23],182,3⟩
private def a198 : Row := ⟨1,![198,210,184,211],![0,7,8,9],![c0,c18,c20,c14],184,2⟩
private def a199 : Row := ⟨2,![199,185,210,186],![0,11,12,13],![c0,c20,c14,c18],185,1⟩
private def a200 : Row := ⟨1,![200,187,188,212],![0,7,8,9],![c0,c20,c16,c12],187,1⟩
private def a201 : Row := ⟨1,![201,212,213,187],![0,7,8,9],![c0,c16,c20,c22],187,3⟩
private def a202 : Row := ⟨1,![202,190,214,189],![0,7,8,9],![c0,c19,c16,c22],189,3⟩
private def a203 : Row := ⟨2,![203,215,190,213],![0,11,12,14],![c0,c16,c22,c19],190,2⟩
private def a204 : Row := ⟨1,![204,216,191,217],![0,7,8,9],![c0,c18,c21,c15],191,2⟩
private def a205 : Row := ⟨2,![205,192,216,193],![0,11,12,13],![c0,c21,c15,c18],192,1⟩
private def a206 : Row := ⟨1,![206,194,195,218],![0,7,8,9],![c0,c21,c17,c13],194,1⟩
private def a207 : Row := ⟨1,![207,218,219,194],![0,7,8,9],![c0,c17,c21,c23],194,3⟩
private def a208 : Row := ⟨1,![208,197,220,196],![0,7,8,9],![c0,c19,c17,c23],196,3⟩
private def a209 : Row := ⟨2,![209,221,197,219],![0,11,12,14],![c0,c17,c23,c19],197,2⟩
private def a210 : Row := ⟨1,![210,198,199,222],![0,7,8,9],![c0,c20,c18,c14],198,1⟩
private def a211 : Row := ⟨1,![211,222,223,198],![0,7,8,9],![c0,c18,c20,c24],198,3⟩
private def a212 : Row := ⟨1,![212,201,224,200],![0,7,8,9],![c0,c20,c16,c22],200,3⟩
private def a213 : Row := ⟨2,![213,225,201,203],![0,11,12,14],![c0,c16,c22,c20],201,2⟩
private def a214 : Row := ⟨2,![214,226,202,227],![0,11,12,13],![c0,c19,c22,c16],202,2⟩
private def a215 : Row := ⟨3,![215,203,226,225],![0,17,18,21],![c0,c22,c16,c19],203,1⟩
private def a216 : Row := ⟨1,![216,204,205,228],![0,7,8,9],![c0,c21,c18,c15],204,1⟩
private def a217 : Row := ⟨1,![217,228,229,204],![0,7,8,9],![c0,c18,c21,c24],204,3⟩
private def a218 : Row := ⟨1,![218,207,230,206],![0,7,8,9],![c0,c21,c17,c23],206,3⟩
private def a219 : Row := ⟨2,![219,231,207,209],![0,11,12,14],![c0,c17,c23,c21],207,2⟩
private def a220 : Row := ⟨2,![220,232,208,233],![0,11,12,13],![c0,c19,c23,c17],208,2⟩
private def a221 : Row := ⟨3,![221,209,232,231],![0,17,18,21],![c0,c23,c17,c19],209,1⟩
private def a222 : Row := ⟨1,![222,211,234,210],![0,7,8,9],![c0,c20,c18,c24],210,3⟩
private def a223 : Row := ⟨2,![223,235,211,229],![0,11,12,14],![c0,c18,c24,c20],211,2⟩
private def a224 : Row := ⟨2,![224,236,212,237],![0,11,12,13],![c0,c20,c22,c16],212,2⟩
private def a225 : Row := ⟨3,![225,213,236,215],![0,17,18,21],![c0,c22,c16,c20],213,1⟩
private def a226 : Row := ⟨3,![226,214,215,238],![0,17,18,19],![c0,c22,c19,c16],214,1⟩
private def a227 : Row := ⟨0,![227,238,233,214],![0,1,2,4],![c0,c19,c22,c23],214,3⟩
private def a228 : Row := ⟨1,![228,217,239,216],![0,7,8,9],![c0,c21,c18,c24],216,3⟩
private def a229 : Row := ⟨2,![229,240,217,223],![0,11,12,14],![c0,c18,c24,c21],217,2⟩
private def a230 : Row := ⟨2,![230,241,218,242],![0,11,12,13],![c0,c21,c23,c17],218,2⟩
private def a231 : Row := ⟨3,![231,219,241,221],![0,17,18,21],![c0,c23,c17,c21],219,1⟩
private def a232 : Row := ⟨3,![232,220,221,243],![0,17,18,19],![c0,c23,c19,c17],220,1⟩
private def a233 : Row := ⟨0,![233,243,227,220],![0,1,2,4],![c0,c19,c23,c22],220,3⟩
private def a234 : Row := ⟨2,![234,244,222,245],![0,11,12,13],![c0,c20,c24,c18],222,2⟩
private def a235 : Row := ⟨3,![235,223,244,240],![0,17,18,21],![c0,c24,c18,c20],223,1⟩
private def a236 : Row := ⟨3,![236,224,225,246],![0,17,18,19],![c0,c22,c20,c16],224,1⟩
private def a237 : Row := ⟨0,![237,246,245,224],![0,1,2,4],![c0,c20,c22,c24],224,3⟩
private def a238 : Row := ⟨0,![238,227,247,226],![0,1,2,5],![c0,c22,c19,c23],226,3⟩
private def a239 : Row := ⟨2,![239,248,228,249],![0,11,12,13],![c0,c21,c24,c18],228,2⟩
private def a240 : Row := ⟨3,![240,229,248,235],![0,17,18,21],![c0,c24,c18,c21],229,1⟩
private def a241 : Row := ⟨3,![241,230,231,250],![0,17,18,19],![c0,c23,c21,c17],230,1⟩
private def a242 : Row := ⟨0,![242,250,249,230],![0,1,2,4],![c0,c21,c23,c24],230,3⟩
private def a243 : Row := ⟨0,![243,233,251,232],![0,1,2,5],![c0,c23,c19,c22],232,3⟩
private def a244 : Row := ⟨3,![244,234,235,252],![0,17,18,19],![c0,c24,c20,c18],234,1⟩
private def a245 : Row := ⟨0,![245,252,237,234],![0,1,2,4],![c0,c20,c24,c22],234,3⟩
private def a246 : Row := ⟨0,![246,237,253,236],![0,1,2,5],![c0,c22,c20,c24],236,3⟩
private def a247 : Row := ⟨0,![247,251,238,254],![0,1,2,3],![c0,c22,c23,c19],238,2⟩
private def a248 : Row := ⟨3,![248,239,240,255],![0,17,18,19],![c0,c24,c21,c18],239,1⟩
private def a249 : Row := ⟨0,![249,255,242,239],![0,1,2,4],![c0,c21,c24,c23],239,3⟩
private def a250 : Row := ⟨0,![250,242,256,241],![0,1,2,5],![c0,c23,c21,c24],241,3⟩
private def a251 : Row := ⟨0,![251,247,243,257],![0,1,2,3],![c0,c23,c22,c19],243,2⟩
private def a252 : Row := ⟨0,![252,245,258,244],![0,1,2,5],![c0,c24,c20,c22],244,3⟩
private def a253 : Row := ⟨0,![253,258,246,259],![0,1,2,3],![c0,c22,c24,c20],246,2⟩
private def a254 : Row := ⟨0,![254,257,259,247],![0,1,2,3],![c0,c22,c23,c24],247,3⟩
private def a255 : Row := ⟨0,![255,249,260,248],![0,1,2,5],![c0,c24,c21,c23],248,3⟩
private def a256 : Row := ⟨0,![256,260,250,261],![0,1,2,3],![c0,c23,c24,c21],250,2⟩
private def a257 : Row := ⟨0,![257,254,261,251],![0,1,2,3],![c0,c23,c22,c24],251,3⟩
private def a258 : Row := ⟨0,![258,253,252,262],![0,1,2,3],![c0,c24,c22,c20],252,2⟩
private def a259 : Row := ⟨0,![259,262,254,253],![0,1,2,3],![c0,c22,c24,c23],253,3⟩
private def a260 : Row := ⟨0,![260,256,255,263],![0,1,2,3],![c0,c24,c23,c21],255,2⟩
private def a261 : Row := ⟨0,![261,263,257,256],![0,1,2,3],![c0,c23,c24,c22],256,3⟩
private def a262 : Row := ⟨0,![262,259,263,258],![0,1,2,3],![c0,c24,c22,c23],258,3⟩
private def a263 : Row := ⟨0,![263,261,262,260],![0,1,2,3],![c0,c24,c23,c22],260,3⟩

private def row (t : Fin 264) : Row := (if t.val < 132 then (if t.val < 66 then (if t.val < 33 then (if t.val < 16 then (if t.val < 8 then (if t.val < 4 then (if t.val < 2 then (if t.val < 1 then a0 else a1) else (if t.val < 3 then a2 else a3)) else (if t.val < 6 then (if t.val < 5 then a4 else a5) else (if t.val < 7 then a6 else a7))) else (if t.val < 12 then (if t.val < 10 then (if t.val < 9 then a8 else a9) else (if t.val < 11 then a10 else a11)) else (if t.val < 14 then (if t.val < 13 then a12 else a13) else (if t.val < 15 then a14 else a15)))) else (if t.val < 24 then (if t.val < 20 then (if t.val < 18 then (if t.val < 17 then a16 else a17) else (if t.val < 19 then a18 else a19)) else (if t.val < 22 then (if t.val < 21 then a20 else a21) else (if t.val < 23 then a22 else a23))) else (if t.val < 28 then (if t.val < 26 then (if t.val < 25 then a24 else a25) else (if t.val < 27 then a26 else a27)) else (if t.val < 30 then (if t.val < 29 then a28 else a29) else (if t.val < 31 then a30 else (if t.val < 32 then a31 else a32)))))) else (if t.val < 49 then (if t.val < 41 then (if t.val < 37 then (if t.val < 35 then (if t.val < 34 then a33 else a34) else (if t.val < 36 then a35 else a36)) else (if t.val < 39 then (if t.val < 38 then a37 else a38) else (if t.val < 40 then a39 else a40))) else (if t.val < 45 then (if t.val < 43 then (if t.val < 42 then a41 else a42) else (if t.val < 44 then a43 else a44)) else (if t.val < 47 then (if t.val < 46 then a45 else a46) else (if t.val < 48 then a47 else a48)))) else (if t.val < 57 then (if t.val < 53 then (if t.val < 51 then (if t.val < 50 then a49 else a50) else (if t.val < 52 then a51 else a52)) else (if t.val < 55 then (if t.val < 54 then a53 else a54) else (if t.val < 56 then a55 else a56))) else (if t.val < 61 then (if t.val < 59 then (if t.val < 58 then a57 else a58) else (if t.val < 60 then a59 else a60)) else (if t.val < 63 then (if t.val < 62 then a61 else a62) else (if t.val < 64 then a63 else (if t.val < 65 then a64 else a65))))))) else (if t.val < 99 then (if t.val < 82 then (if t.val < 74 then (if t.val < 70 then (if t.val < 68 then (if t.val < 67 then a66 else a67) else (if t.val < 69 then a68 else a69)) else (if t.val < 72 then (if t.val < 71 then a70 else a71) else (if t.val < 73 then a72 else a73))) else (if t.val < 78 then (if t.val < 76 then (if t.val < 75 then a74 else a75) else (if t.val < 77 then a76 else a77)) else (if t.val < 80 then (if t.val < 79 then a78 else a79) else (if t.val < 81 then a80 else a81)))) else (if t.val < 90 then (if t.val < 86 then (if t.val < 84 then (if t.val < 83 then a82 else a83) else (if t.val < 85 then a84 else a85)) else (if t.val < 88 then (if t.val < 87 then a86 else a87) else (if t.val < 89 then a88 else a89))) else (if t.val < 94 then (if t.val < 92 then (if t.val < 91 then a90 else a91) else (if t.val < 93 then a92 else a93)) else (if t.val < 96 then (if t.val < 95 then a94 else a95) else (if t.val < 97 then a96 else (if t.val < 98 then a97 else a98)))))) else (if t.val < 115 then (if t.val < 107 then (if t.val < 103 then (if t.val < 101 then (if t.val < 100 then a99 else a100) else (if t.val < 102 then a101 else a102)) else (if t.val < 105 then (if t.val < 104 then a103 else a104) else (if t.val < 106 then a105 else a106))) else (if t.val < 111 then (if t.val < 109 then (if t.val < 108 then a107 else a108) else (if t.val < 110 then a109 else a110)) else (if t.val < 113 then (if t.val < 112 then a111 else a112) else (if t.val < 114 then a113 else a114)))) else (if t.val < 123 then (if t.val < 119 then (if t.val < 117 then (if t.val < 116 then a115 else a116) else (if t.val < 118 then a117 else a118)) else (if t.val < 121 then (if t.val < 120 then a119 else a120) else (if t.val < 122 then a121 else a122))) else (if t.val < 127 then (if t.val < 125 then (if t.val < 124 then a123 else a124) else (if t.val < 126 then a125 else a126)) else (if t.val < 129 then (if t.val < 128 then a127 else a128) else (if t.val < 130 then a129 else (if t.val < 131 then a130 else a131)))))))) else (if t.val < 198 then (if t.val < 165 then (if t.val < 148 then (if t.val < 140 then (if t.val < 136 then (if t.val < 134 then (if t.val < 133 then a132 else a133) else (if t.val < 135 then a134 else a135)) else (if t.val < 138 then (if t.val < 137 then a136 else a137) else (if t.val < 139 then a138 else a139))) else (if t.val < 144 then (if t.val < 142 then (if t.val < 141 then a140 else a141) else (if t.val < 143 then a142 else a143)) else (if t.val < 146 then (if t.val < 145 then a144 else a145) else (if t.val < 147 then a146 else a147)))) else (if t.val < 156 then (if t.val < 152 then (if t.val < 150 then (if t.val < 149 then a148 else a149) else (if t.val < 151 then a150 else a151)) else (if t.val < 154 then (if t.val < 153 then a152 else a153) else (if t.val < 155 then a154 else a155))) else (if t.val < 160 then (if t.val < 158 then (if t.val < 157 then a156 else a157) else (if t.val < 159 then a158 else a159)) else (if t.val < 162 then (if t.val < 161 then a160 else a161) else (if t.val < 163 then a162 else (if t.val < 164 then a163 else a164)))))) else (if t.val < 181 then (if t.val < 173 then (if t.val < 169 then (if t.val < 167 then (if t.val < 166 then a165 else a166) else (if t.val < 168 then a167 else a168)) else (if t.val < 171 then (if t.val < 170 then a169 else a170) else (if t.val < 172 then a171 else a172))) else (if t.val < 177 then (if t.val < 175 then (if t.val < 174 then a173 else a174) else (if t.val < 176 then a175 else a176)) else (if t.val < 179 then (if t.val < 178 then a177 else a178) else (if t.val < 180 then a179 else a180)))) else (if t.val < 189 then (if t.val < 185 then (if t.val < 183 then (if t.val < 182 then a181 else a182) else (if t.val < 184 then a183 else a184)) else (if t.val < 187 then (if t.val < 186 then a185 else a186) else (if t.val < 188 then a187 else a188))) else (if t.val < 193 then (if t.val < 191 then (if t.val < 190 then a189 else a190) else (if t.val < 192 then a191 else a192)) else (if t.val < 195 then (if t.val < 194 then a193 else a194) else (if t.val < 196 then a195 else (if t.val < 197 then a196 else a197))))))) else (if t.val < 231 then (if t.val < 214 then (if t.val < 206 then (if t.val < 202 then (if t.val < 200 then (if t.val < 199 then a198 else a199) else (if t.val < 201 then a200 else a201)) else (if t.val < 204 then (if t.val < 203 then a202 else a203) else (if t.val < 205 then a204 else a205))) else (if t.val < 210 then (if t.val < 208 then (if t.val < 207 then a206 else a207) else (if t.val < 209 then a208 else a209)) else (if t.val < 212 then (if t.val < 211 then a210 else a211) else (if t.val < 213 then a212 else a213)))) else (if t.val < 222 then (if t.val < 218 then (if t.val < 216 then (if t.val < 215 then a214 else a215) else (if t.val < 217 then a216 else a217)) else (if t.val < 220 then (if t.val < 219 then a218 else a219) else (if t.val < 221 then a220 else a221))) else (if t.val < 226 then (if t.val < 224 then (if t.val < 223 then a222 else a223) else (if t.val < 225 then a224 else a225)) else (if t.val < 228 then (if t.val < 227 then a226 else a227) else (if t.val < 229 then a228 else (if t.val < 230 then a229 else a230)))))) else (if t.val < 247 then (if t.val < 239 then (if t.val < 235 then (if t.val < 233 then (if t.val < 232 then a231 else a232) else (if t.val < 234 then a233 else a234)) else (if t.val < 237 then (if t.val < 236 then a235 else a236) else (if t.val < 238 then a237 else a238))) else (if t.val < 243 then (if t.val < 241 then (if t.val < 240 then a239 else a240) else (if t.val < 242 then a241 else a242)) else (if t.val < 245 then (if t.val < 244 then a243 else a244) else (if t.val < 246 then a245 else a246)))) else (if t.val < 255 then (if t.val < 251 then (if t.val < 249 then (if t.val < 248 then a247 else a248) else (if t.val < 250 then a249 else a250)) else (if t.val < 253 then (if t.val < 252 then a251 else a252) else (if t.val < 254 then a253 else a254))) else (if t.val < 259 then (if t.val < 257 then (if t.val < 256 then a255 else a256) else (if t.val < 258 then a257 else a258)) else (if t.val < 261 then (if t.val < 260 then a259 else a260) else (if t.val < 262 then a261 else (if t.val < 263 then a262 else a263)))))))))

def atlas : Atlas (Fin 264) where
  root := 0
  omitted := 0
  denominator := 24
  tag t := (row t).tag
  turn t := (row t).next
  letter t := (row t).code
  entry t := (row t).matrix

private abbrev stepLaw (t : Fin 264) := ∀ r,r≠atlas.omitted → ∀ j i,productAt true atlas t r j i
private theorem stepLawB0 : block stepLaw 0 := by decide
private theorem stepLawB1 : block stepLaw 1 := by decide
private theorem stepLawB2 : block stepLaw 2 := by decide
private theorem stepLawB3 : block stepLaw 3 := by decide
private theorem stepLawB4 : block stepLaw 4 := by decide
private theorem stepLawB5 : block stepLaw 5 := by decide
private theorem stepLawB6 : block stepLaw 6 := by decide
private theorem stepLawB7 : block stepLaw 7 := by decide
private theorem stepLawB8 : block stepLaw 8 := by decide
private theorem stepLawB9 : block stepLaw 9 := by decide
private theorem stepLawB10 : block stepLaw 10 := by decide
private theorem stepLawB11 : block stepLaw 11 := by decide
private theorem stepLawB12 : block stepLaw 12 := by decide
private theorem stepLawB13 : block stepLaw 13 := by decide
private theorem stepLawB14 : block stepLaw 14 := by decide
private theorem stepLawB15 : block stepLaw 15 := by decide
private theorem stepLawB16 : block stepLaw 16 := by decide
private theorem stepLawB17 : block stepLaw 17 := by decide
private theorem stepLawB18 : block stepLaw 18 := by decide
private theorem stepLawB19 : block stepLaw 19 := by decide
private theorem stepLawB20 : block stepLaw 20 := by decide
private theorem stepLawB21 : block stepLaw 21 := by decide
private theorem stepLawB22 : block stepLaw 22 := by decide
private theorem stepLawB23 : block stepLaw 23 := by decide
private theorem stepLawB24 : block stepLaw 24 := by decide
private theorem stepLawB25 : block stepLaw 25 := by decide
private theorem stepLawB26 : block stepLaw 26 := by decide
private theorem stepLawB27 : block stepLaw 27 := by decide
private theorem stepLawB28 : block stepLaw 28 := by decide
private theorem stepLawB29 : block stepLaw 29 := by decide
private theorem stepLawB30 : block stepLaw 30 := by decide
private theorem stepLawB31 : block stepLaw 31 := by decide
private theorem stepLawB32 : block stepLaw 32 := by decide
private theorem stepLawB33 : block stepLaw 33 := by decide
private theorem stepLawB34 : block stepLaw 34 := by decide
private theorem stepLawB35 : block stepLaw 35 := by decide
private theorem stepLawB36 : block stepLaw 36 := by decide
private theorem stepLawB37 : block stepLaw 37 := by decide
private theorem stepLawB38 : block stepLaw 38 := by decide
private theorem stepLawB39 : block stepLaw 39 := by decide
private theorem stepLawB40 : block stepLaw 40 := by decide
private theorem stepLawB41 : block stepLaw 41 := by decide
private theorem stepLawB42 : block stepLaw 42 := by decide
private theorem stepLawB43 : block stepLaw 43 := by decide
private theorem stepLawB44 : block stepLaw 44 := by decide
private theorem stepLawB45 : block stepLaw 45 := by decide
private theorem stepLawB46 : block stepLaw 46 := by decide
private theorem stepLawB47 : block stepLaw 47 := by decide
private theorem stepLawB48 : block stepLaw 48 := by decide
private theorem stepLawB49 : block stepLaw 49 := by decide
private theorem stepLawB50 : block stepLaw 50 := by decide
private theorem stepLawB51 : block stepLaw 51 := by decide
private theorem stepLawB52 : block stepLaw 52 := by decide
private theorem stepLawB53 : block stepLaw 53 := by decide
private theorem stepLawB54 : block stepLaw 54 := by decide
private theorem stepLawB55 : block stepLaw 55 := by decide
private theorem stepLawB56 : block stepLaw 56 := by decide
private theorem stepLawB57 : block stepLaw 57 := by decide
private theorem stepLawB58 : block stepLaw 58 := by decide
private theorem stepLawB59 : block stepLaw 59 := by decide
private theorem stepLawB60 : block stepLaw 60 := by decide
private theorem stepLawB61 : block stepLaw 61 := by decide
private theorem stepLawB62 : block stepLaw 62 := by decide
private theorem stepLawB63 : block stepLaw 63 := by decide
private theorem stepLawB64 : block stepLaw 64 := by decide
private theorem stepLawB65 : block stepLaw 65 := by decide
private theorem stepLawAll : ∀ t,stepLaw t := by
  refine from_blocks (k:=66) stepLaw (by decide) ?_
  intro i; fin_cases i
  · exact stepLawB0
  · exact stepLawB1
  · exact stepLawB2
  · exact stepLawB3
  · exact stepLawB4
  · exact stepLawB5
  · exact stepLawB6
  · exact stepLawB7
  · exact stepLawB8
  · exact stepLawB9
  · exact stepLawB10
  · exact stepLawB11
  · exact stepLawB12
  · exact stepLawB13
  · exact stepLawB14
  · exact stepLawB15
  · exact stepLawB16
  · exact stepLawB17
  · exact stepLawB18
  · exact stepLawB19
  · exact stepLawB20
  · exact stepLawB21
  · exact stepLawB22
  · exact stepLawB23
  · exact stepLawB24
  · exact stepLawB25
  · exact stepLawB26
  · exact stepLawB27
  · exact stepLawB28
  · exact stepLawB29
  · exact stepLawB30
  · exact stepLawB31
  · exact stepLawB32
  · exact stepLawB33
  · exact stepLawB34
  · exact stepLawB35
  · exact stepLawB36
  · exact stepLawB37
  · exact stepLawB38
  · exact stepLawB39
  · exact stepLawB40
  · exact stepLawB41
  · exact stepLawB42
  · exact stepLawB43
  · exact stepLawB44
  · exact stepLawB45
  · exact stepLawB46
  · exact stepLawB47
  · exact stepLawB48
  · exact stepLawB49
  · exact stepLawB50
  · exact stepLawB51
  · exact stepLawB52
  · exact stepLawB53
  · exact stepLawB54
  · exact stepLawB55
  · exact stepLawB56
  · exact stepLawB57
  · exact stepLawB58
  · exact stepLawB59
  · exact stepLawB60
  · exact stepLawB61
  · exact stepLawB62
  · exact stepLawB63
  · exact stepLawB64
  · exact stepLawB65

theorem checked : Checked true atlas where
  positive := by decide
  start := by unfold origin; decide
  labels := by unfold typed; decide
  paths := paths_of_parents atlas (fun t=>(row t).parent) (fun t=>(row t).color) (by decide)
  products := stepLawAll

end
end SquareHex.MixedMoves.MixedFan73T00
#print axioms SquareHex.MixedMoves.MixedFan73T00.checked
