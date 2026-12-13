import MixedFan73T00
import MixedTemplateSeparation
import MixedCertificateBlocks

namespace SquareHex.MixedMoves.MixedFan73T00Sep
open Template MixedFan73T00
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

private def w0 : Col := ![(0,0),(1,0),(-1,0),(0,0)]
private def w1 : Col := ![(0,0),(0,0),(1,0),(-1,0)]
private def w2 : Col := ![(0,0),(0,0),(0,0),(1,0)]
private def w3 : Col := ![(0,0),(1,0),(0,0),(-1,0)]
private def w4 : Col := ![(0,0),(0,0),(1,0),(0,0)]
private def w5 : Col := ![(0,0),(0,0),(8,0),(9,1)]
private def w6 : Col := ![(0,0),(1,0),(0,0),(0,0)]
private def w7 : Col := ![(0,0),(8,0),(0,0),(9,1)]
private def w8 : Col := ![(0,0),(0,0),(6,0),(9,-1)]
private def w9 : Col := ![(0,0),(0,0),(8,0),(1,1)]
private def w10 : Col := ![(0,0),(6,0),(0,0),(9,-1)]
private def w11 : Col := ![(0,0),(8,0),(0,0),(1,1)]
private def w12 : Col := ![(0,0),(8,0),(9,1),(0,0)]
private def w13 : Col := ![(0,0),(0,0),(4,0),(-1,1)]
private def w14 : Col := ![(0,0),(0,0),(8,0),(7,-1)]
private def w15 : Col := ![(0,0),(6,0),(9,-1),(0,0)]
private def w16 : Col := ![(0,0),(4,0),(0,0),(-1,1)]
private def w17 : Col := ![(0,0),(8,0),(0,0),(7,-1)]
private def w18 : Col := ![(0,0),(8,0),(1,1),(0,0)]
private def w19 : Col := ![(0,0),(0,0),(2,0),(7,1)]
private def w20 : Col := ![(0,0),(24,0),(12,4),(21,5)]
private def w21 : Col := ![(0,0),(4,0),(3,1),(3,1)]
private def w22 : Col := ![(0,0),(4,0),(-1,1),(0,0)]
private def w23 : Col := ![(0,0),(2,0),(0,0),(7,1)]
private def w24 : Col := ![(0,0),(16,0),(-12,4),(17,1)]
private def w25 : Col := ![(0,0),(6,0),(-3,1),(6,0)]
private def w26 : Col := ![(0,0),(8,0),(7,-1),(0,0)]
private def w27 : Col := ![(0,0),(24,0),(21,5),(12,4)]
private def w28 : Col := ![(0,0),(4,0),(4,0),(1,1)]
private def w29 : Col := ![(0,0),(12,0),(3,1),(12,2)]
private def w30 : Col := ![(0,0),(2,0),(7,1),(0,0)]
private def w31 : Col := ![(0,0),(16,0),(-21,5),(17,-1)]
private def w32 : Col := ![(0,0),(4,0),(-6,2),(5,1)]
private def w33 : Col := ![(0,0),(16,0),(17,1),(-12,4)]
private def w34 : Col := ![(0,0),(6,0),(6,0),(-3,1)]
private def w35 : Col := ![(0,0),(4,0),(1,1),(4,0)]
private def w36 : Col := ![(0,0),(12,0),(12,2),(3,1)]
private def w37 : Col := ![(0,0),(16,0),(17,-1),(-21,5)]
private def w38 : Col := ![(0,0),(8,0),(-1,1),(-1,1)]
private def w39 : Col := ![(0,0),(2,0),(24,-4),(-5,1)]
private def w40 : Col := ![(0,0),(4,0),(5,1),(-6,2)]
private def w41 : Col := ![(0,0),(4,0),(-1,1),(6,0)]
private def w42 : Col := ![(0,0),(16,0),(4,4),(31,-1)]
private def w43 : Col := ![(0,0),(2,0),(-5,1),(24,-4)]
private def w44 : Col := ![(0,0),(16,0),(2,2),(3,3)]
private def w45 : Col := ![(0,0),(8,0),(-1,1),(-4,2)]
private def w46 : Col := ![(0,0),(4,0),(6,0),(-1,1)]
private def w47 : Col := ![(0,0),(16,0),(31,-1),(4,4)]
private def w48 : Col := ![(0,0),(8,0),(-10,2),(5,1)]
private def w49 : Col := ![(0,0),(8,0),(7,1),(3,1)]
private def w50 : Col := ![(0,0),(6,0),(4,0),(-1,1)]
private def w51 : Col := ![(0,0),(58,0),(31,1),(16,8)]
private def w52 : Col := ![(0,0),(8,0),(20,4),(29,5)]
private def w53 : Col := ![(0,0),(4,0),(14,-2),(-3,1)]
private def w54 : Col := ![(0,0),(16,0),(3,3),(2,2)]
private def w55 : Col := ![(0,0),(8,0),(-4,2),(-1,1)]
private def w56 : Col := ![(0,0),(8,0),(5,1),(-10,2)]
private def w57 : Col := ![(0,0),(8,0),(3,1),(7,1)]
private def w58 : Col := ![(0,0),(4,0),(3,1),(2,0)]
private def w59 : Col := ![(0,0),(6,0),(-1,1),(4,0)]
private def w60 : Col := ![(0,0),(58,0),(16,8),(31,1)]
private def w61 : Col := ![(0,0),(2,0),(-10,2),(29,-5)]
private def w62 : Col := ![(0,0),(6,0),(-6,2),(3,1)]
private def w63 : Col := ![(0,0),(12,0),(-6,2),(-3,1)]
private def w64 : Col := ![(0,0),(8,0),(29,5),(20,4)]
private def w65 : Col := ![(0,0),(4,0),(-3,1),(14,-2)]
private def w66 : Col := ![(0,0),(4,0),(2,0),(3,1)]
private def w67 : Col := ![(0,0),(1,0),(1,0),(1,0)]
private def w68 : Col := ![(0,0),(2,0),(29,-5),(-10,2)]
private def w69 : Col := ![(0,0),(6,0),(3,1),(-6,2)]
private def w70 : Col := ![(0,0),(2,0),(4,0),(3,1)]
private def w71 : Col := ![(0,0),(12,0),(-3,1),(-6,2)]
private def w72 : Col := ![(0,0),(2,0),(3,1),(4,0)]
private def w73 : Col := ![(0,0),(16,0),(1,-1),(7,1)]
private def w74 : Col := ![(0,0),(4,0),(10,2),(1,1)]
private def w75 : Col := ![(0,0),(4,0),(-2,-2),(-5,-1)]
private def w76 : Col := ![(0,0),(4,0),(-5,1),(7,-1)]
private def w77 : Col := ![(0,0),(16,0),(7,1),(1,-1)]
private def w78 : Col := ![(0,0),(4,0),(1,1),(10,2)]
private def w79 : Col := ![(0,0),(8,0),(-16,4),(11,-1)]
private def w80 : Col := ![(0,0),(2,0),(14,-2),(5,-1)]
private def w81 : Col := ![(0,0),(8,0),(-1,1),(14,2)]
private def w82 : Col := ![(0,0),(68,0),(32,8),(11,7)]
private def w83 : Col := ![(0,0),(4,0),(-5,-1),(-2,-2)]
private def w84 : Col := ![(0,0),(4,0),(7,-1),(-5,1)]
private def w85 : Col := ![(0,0),(8,0),(11,-1),(-16,4)]
private def w86 : Col := ![(0,0),(8,0),(8,0),(-13,3)]
private def w87 : Col := ![(0,0),(68,0),(-4,16),(47,-1)]
private def w88 : Col := ![(0,0),(2,0),(5,-1),(14,-2)]
private def w89 : Col := ![(0,0),(8,0),(14,2),(-1,1)]
private def w90 : Col := ![(0,0),(22,0),(22,2),(-11,7)]
private def w91 : Col := ![(0,0),(124,0),(4,16),(-5,11)]
private def w92 : Col := ![(0,0),(68,0),(11,7),(32,8)]
private def w93 : Col := ![(0,0),(8,0),(-13,3),(8,0)]
private def w94 : Col := ![(0,0),(68,0),(47,-1),(-4,16)]
private def w95 : Col := ![(0,0),(8,0),(-2,2),(-3,1)]
private def w96 : Col := ![(0,0),(22,0),(-11,7),(22,2)]
private def w97 : Col := ![(0,0),(16,0),(13,3),(13,3)]
private def w98 : Col := ![(0,0),(32,0),(47,1),(5,11)]
private def w99 : Col := ![(0,0),(32,0),(4,4),(15,-1)]
private def w100 : Col := ![(0,0),(124,0),(-5,11),(4,16)]
private def w101 : Col := ![(0,0),(8,0),(-3,1),(-2,2)]
private def w102 : Col := ![(0,0),(116,0),(11,9),(11,9)]
private def w103 : Col := ![(0,0),(32,0),(5,11),(47,1)]
private def w104 : Col := ![(0,0),(6,0),(6,2),(15,1)]
private def w105 : Col := ![(0,0),(22,0),(-11,9),(22,0)]
private def w106 : Col := ![(0,0),(32,0),(15,-1),(4,4)]
private def w107 : Col := ![(0,0),(4,0),(-26,6),(-17,3)]
private def w108 : Col := ![(0,0),(6,0),(15,1),(6,2)]
private def w109 : Col := ![(0,0),(64,0),(13,3),(19,-3)]
private def w110 : Col := ![(0,0),(22,0),(22,0),(-11,9)]
private def w111 : Col := ![(0,0),(4,0),(-17,3),(-26,6)]
private def w112 : Col := ![(0,0),(2,0),(17,3),(38,6)]
private def w113 : Col := ![(0,0),(64,0),(19,-3),(13,3)]
private def w114 : Col := ![(0,0),(2,0),(38,6),(17,3)]
private def w115 : Col := ![(0,0),(2,0),(2,0),(-1,0)]
private def w116 : Col := ![(0,0),(2,0),(-1,0),(2,0)]
private def w117 : Col := ![(0,0),(1,0),(-2,0),(-2,0)]
private def w118 : Col := ![(0,0),(8,0),(7,1),(6,2)]
private def w119 : Col := ![(0,0),(2,0),(7,-1),(-3,1)]
private def w120 : Col := ![(0,0),(8,0),(6,2),(7,1)]
private def w121 : Col := ![(0,0),(12,0),(-6,2),(3,1)]
private def w122 : Col := ![(0,0),(2,0),(-3,1),(7,-1)]
private def w123 : Col := ![(0,0),(12,0),(3,1),(-6,2)]
private def w124 : Col := ![(0,0),(16,0),(17,1),(3,3)]
private def w125 : Col := ![(0,0),(12,0),(-3,-1),(3,1)]
private def w126 : Col := ![(0,0),(16,0),(17,-1),(-3,3)]
private def w127 : Col := ![(0,0),(2,0),(3,-1),(-2,0)]
private def w128 : Col := ![(0,0),(16,0),(3,3),(17,1)]
private def w129 : Col := ![(0,0),(12,0),(3,1),(-3,-1)]
private def w130 : Col := ![(0,0),(6,0),(-1,1),(1,1)]
private def w131 : Col := ![(0,0),(2,0),(-3,1),(-2,0)]
private def w132 : Col := ![(0,0),(16,0),(-3,3),(17,-1)]
private def w133 : Col := ![(0,0),(2,0),(-2,0),(3,-1)]
private def w134 : Col := ![(0,0),(6,0),(1,1),(-1,1)]
private def w135 : Col := ![(0,0),(2,0),(-2,0),(-3,1)]
private def v0 : Col := ![(24,0),(0,0),(0,0),(0,0)]
private def v1 : Col := ![(24,0),(24,0),(0,0),(0,0)]
private def v2 : Col := ![(0,0),(24,0),(24,0),(0,0)]
private def v3 : Col := ![(-24,0),(24,0),(24,0),(24,0)]
private def v4 : Col := ![(24,0),(0,0),(24,0),(0,0)]
private def v5 : Col := ![(0,0),(24,0),(0,0),(24,0)]
private def v6 : Col := ![(24,0),(27,3),(27,3),(-24,0)]
private def v7 : Col := ![(0,0),(0,0),(24,0),(24,0)]
private def v8 : Col := ![(24,0),(0,0),(0,0),(24,0)]
private def v9 : Col := ![(24,0),(27,3),(-24,0),(27,3)]
private def v10 : Col := ![(48,0),(27,3),(3,3),(-24,0)]
private def v11 : Col := ![(24,0),(-24,0),(27,3),(27,3)]
private def v12 : Col := ![(48,0),(3,3),(27,3),(-24,0)]
private def v13 : Col := ![(48,0),(27,3),(-24,0),(3,3)]
private def v14 : Col := ![(72,0),(3,3),(3,3),(-24,0)]
private def v15 : Col := ![(102,18),(72,12),(12,0),(-42,-6)]
private def v16 : Col := ![(48,0),(-24,0),(27,3),(3,3)]
private def v17 : Col := ![(102,18),(12,0),(72,12),(-42,-6)]
private def v18 : Col := ![(48,0),(3,3),(-24,0),(27,3)]
private def v19 : Col := ![(72,0),(3,3),(-24,0),(3,3)]
private def v20 : Col := ![(102,18),(72,12),(-42,-6),(12,0)]
private def v21 : Col := ![(39,9),(45,3),(3,-3),(3,-3)]
private def v22 : Col := ![(48,0),(-24,0),(3,3),(27,3)]
private def v23 : Col := ![(72,0),(-24,0),(3,3),(3,3)]
private def v24 : Col := ![(102,18),(-42,-6),(72,12),(12,0)]
private def v25 : Col := ![(39,9),(3,-3),(45,3),(3,-3)]
private def v26 : Col := ![(102,18),(12,0),(-42,-6),(72,12)]
private def v27 : Col := ![(63,9),(24,6),(6,0),(-21,-3)]
private def v28 : Col := ![(63,9),(21,3),(3,-3),(3,-3)]
private def v29 : Col := ![(102,18),(-42,-6),(12,0),(72,12)]
private def v30 : Col := ![(63,9),(6,0),(24,6),(-21,-3)]
private def v31 : Col := ![(63,9),(3,-3),(21,3),(3,-3)]
private def v32 : Col := ![(39,9),(3,-3),(3,-3),(45,3)]
private def v33 : Col := ![(63,9),(24,6),(-21,-3),(6,0)]
private def v34 : Col := ![(186,30),(66,14),(6,2),(-54,-10)]
private def v35 : Col := ![(63,9),(-21,-3),(24,6),(6,0)]
private def v36 : Col := ![(186,30),(6,2),(66,14),(-54,-10)]
private def v37 : Col := ![(63,9),(6,0),(-21,-3),(24,6)]
private def v38 : Col := ![(63,9),(3,-3),(3,-3),(21,3)]
private def v39 : Col := ![(186,30),(66,14),(-54,-10),(6,2)]
private def v40 : Col := ![(132,12),(21,5),(-3,5),(-36,-4)]
private def v41 : Col := ![(63,9),(-21,-3),(6,0),(24,6)]
private def v42 : Col := ![(186,30),(-54,-10),(66,14),(6,2)]
private def v43 : Col := ![(132,12),(-3,5),(21,5),(-36,-4)]
private def v44 : Col := ![(186,30),(6,2),(-54,-10),(66,14)]
private def v45 : Col := ![(132,12),(21,5),(-36,-4),(-3,5)]
private def v46 : Col := ![(123,21),(39,5),(-3,-1),(-9,-7)]
private def v47 : Col := ![(108,12),(18,2),(-6,2),(-12,-4)]
private def v48 : Col := ![(192,24),(15,7),(15,7),(-48,-8)]
private def v49 : Col := ![(186,30),(-54,-10),(6,2),(66,14)]
private def v50 : Col := ![(132,12),(-36,-4),(21,5),(-3,5)]
private def v51 : Col := ![(123,21),(-3,-1),(39,5),(-9,-7)]
private def v52 : Col := ![(108,12),(-6,2),(18,2),(-12,-4)]
private def v53 : Col := ![(132,12),(-3,5),(-36,-4),(21,5)]
private def v54 : Col := ![(123,21),(39,5),(-9,-7),(-3,-1)]
private def v55 : Col := ![(108,12),(18,2),(-12,-4),(-6,2)]
private def v56 : Col := ![(192,24),(15,7),(-48,-8),(15,7)]
private def v57 : Col := ![(228,36),(42,10),(-18,-2),(-24,-8)]
private def v58 : Col := ![(132,12),(-36,-4),(-3,5),(21,5)]
private def v59 : Col := ![(123,21),(-9,-7),(39,5),(-3,-1)]
private def v60 : Col := ![(108,12),(-12,-4),(18,2),(-6,2)]
private def v61 : Col := ![(192,24),(-48,-8),(15,7),(15,7)]
private def v62 : Col := ![(228,36),(-18,-2),(42,10),(-24,-8)]
private def v63 : Col := ![(123,21),(-3,-1),(-9,-7),(39,5)]
private def v64 : Col := ![(108,12),(-6,2),(-12,-4),(18,2)]
private def v65 : Col := ![(228,36),(42,10),(-24,-8),(-18,-2)]
private def v66 : Col := ![(168,24),(24,8),(-12,-4),(-12,-4)]
private def v67 : Col := ![(168,24),(12,4),(12,4),(-24,-8)]
private def v68 : Col := ![(123,21),(-9,-7),(-3,-1),(39,5)]
private def v69 : Col := ![(108,12),(-12,-4),(-6,2),(18,2)]
private def v70 : Col := ![(228,36),(-24,-8),(42,10),(-18,-2)]
private def v71 : Col := ![(168,24),(-12,-4),(24,8),(-12,-4)]
private def v72 : Col := ![(228,36),(-18,-2),(-24,-8),(42,10)]
private def v73 : Col := ![(168,24),(12,4),(-24,-8),(12,4)]
private def v74 : Col := ![(213,27),(21,7),(-21,1),(-27,-5)]
private def v75 : Col := ![(153,15),(3,5),(-15,-1),(-15,-1)]
private def v76 : Col := ![(264,48),(27,3),(27,3),(-36,-12)]
private def v77 : Col := ![(228,36),(-24,-8),(-18,-2),(42,10)]
private def v78 : Col := ![(168,24),(-24,-8),(12,4),(12,4)]
private def v79 : Col := ![(213,27),(-21,1),(21,7),(-27,-5)]
private def v80 : Col := ![(153,15),(-15,-1),(3,5),(-15,-1)]
private def v81 : Col := ![(168,24),(-12,-4),(-12,-4),(24,8)]
private def v82 : Col := ![(213,27),(21,7),(-27,-5),(-21,1)]
private def v83 : Col := ![(264,48),(27,3),(-36,-12),(27,3)]
private def v84 : Col := ![(510,90),(54,10),(-6,-2),(-66,-14)]
private def v85 : Col := ![(204,36),(33,1),(9,1),(-24,-8)]
private def v86 : Col := ![(213,27),(-27,-5),(21,7),(-21,1)]
private def v87 : Col := ![(264,48),(-36,-12),(27,3),(27,3)]
private def v88 : Col := ![(510,90),(-6,-2),(54,10),(-66,-14)]
private def v89 : Col := ![(204,36),(9,1),(33,1),(-24,-8)]
private def v90 : Col := ![(213,27),(-21,1),(-27,-5),(21,7)]
private def v91 : Col := ![(153,15),(-15,-1),(-15,-1),(3,5)]
private def v92 : Col := ![(510,90),(54,10),(-66,-14),(-6,-2)]
private def v93 : Col := ![(204,36),(33,1),(-24,-8),(9,1)]
private def v94 : Col := ![(144,24),(15,-1),(15,-1),(-12,-4)]
private def v95 : Col := ![(213,27),(-27,-5),(-21,1),(21,7)]
private def v96 : Col := ![(510,90),(-66,-14),(54,10),(-6,-2)]
private def v97 : Col := ![(204,36),(-24,-8),(33,1),(9,1)]
private def v98 : Col := ![(510,90),(-6,-2),(-66,-14),(54,10)]
private def v99 : Col := ![(204,36),(9,1),(-24,-8),(33,1)]
private def v100 : Col := ![(144,24),(15,-1),(-12,-4),(15,-1)]
private def v101 : Col := ![(225,39),(18,4),(0,-2),(-27,-5)]
private def v102 : Col := ![(510,90),(-66,-14),(-6,-2),(54,10)]
private def v103 : Col := ![(204,36),(-24,-8),(9,1),(33,1)]
private def v104 : Col := ![(144,24),(-12,-4),(15,-1),(15,-1)]
private def v105 : Col := ![(225,39),(0,-2),(18,4),(-27,-5)]
private def v106 : Col := ![(225,39),(18,4),(-27,-5),(0,-2)]
private def v107 : Col := ![(594,102),(44,8),(-16,-4),(-70,-10)]
private def v108 : Col := ![(225,39),(-27,-5),(18,4),(0,-2)]
private def v109 : Col := ![(594,102),(-16,-4),(44,8),(-70,-10)]
private def v110 : Col := ![(225,39),(0,-2),(-27,-5),(18,4)]
private def v111 : Col := ![(594,102),(44,8),(-70,-10),(-16,-4)]
private def v112 : Col := ![(297,39),(11,5),(-31,-1),(-31,-1)]
private def v113 : Col := ![(225,39),(-27,-5),(0,-2),(18,4)]
private def v114 : Col := ![(594,102),(-70,-10),(44,8),(-16,-4)]
private def v115 : Col := ![(297,39),(-31,-1),(11,5),(-31,-1)]
private def v116 : Col := ![(594,102),(-16,-4),(-70,-10),(44,8)]
private def v117 : Col := ![(288,48),(23,-1),(-1,-1),(-28,-4)]
private def v118 : Col := ![(192,24),(8,0),(-16,0),(-16,0)]
private def v119 : Col := ![(594,102),(-70,-10),(-16,-4),(44,8)]
private def v120 : Col := ![(288,48),(-1,-1),(23,-1),(-28,-4)]
private def v121 : Col := ![(192,24),(-16,0),(8,0),(-16,0)]
private def v122 : Col := ![(297,39),(-31,-1),(-31,-1),(11,5)]
private def v123 : Col := ![(288,48),(23,-1),(-28,-4),(-1,-1)]
private def v124 : Col := ![(432,72),(7,-1),(7,-1),(-44,-4)]
private def v125 : Col := ![(288,48),(-28,-4),(23,-1),(-1,-1)]
private def v126 : Col := ![(288,48),(-1,-1),(-28,-4),(23,-1)]
private def v127 : Col := ![(192,24),(-16,0),(-16,0),(8,0)]
private def v128 : Col := ![(432,72),(7,-1),(-44,-4),(7,-1)]
private def v129 : Col := ![(288,48),(-28,-4),(-1,-1),(23,-1)]
private def v130 : Col := ![(432,72),(-44,-4),(7,-1),(7,-1)]
private def v131 : Col := ![(336,48),(-8,0),(-8,0),(-32,0)]
private def v132 : Col := ![(336,48),(-8,0),(-32,0),(-8,0)]
private def v133 : Col := ![(480,72),(-24,0),(-24,0),(-24,0)]
private def v134 : Col := ![(336,48),(-32,0),(-8,0),(-8,0)]
private def wallRow (t : Fin 136) : Col := (if t.val<68 then (if t.val<34 then (if t.val<17 then (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then w0 else w1) else (if t.val<3 then w2 else w3)) else (if t.val<6 then (if t.val<5 then w4 else w5) else (if t.val<7 then w6 else w7))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then w8 else w9) else (if t.val<11 then w10 else w11)) else (if t.val<14 then (if t.val<13 then w12 else w13) else (if t.val<15 then w14 else (if t.val<16 then w15 else w16))))) else (if t.val<25 then (if t.val<21 then (if t.val<19 then (if t.val<18 then w17 else w18) else (if t.val<20 then w19 else w20)) else (if t.val<23 then (if t.val<22 then w21 else w22) else (if t.val<24 then w23 else w24))) else (if t.val<29 then (if t.val<27 then (if t.val<26 then w25 else w26) else (if t.val<28 then w27 else w28)) else (if t.val<31 then (if t.val<30 then w29 else w30) else (if t.val<32 then w31 else (if t.val<33 then w32 else w33)))))) else (if t.val<51 then (if t.val<42 then (if t.val<38 then (if t.val<36 then (if t.val<35 then w34 else w35) else (if t.val<37 then w36 else w37)) else (if t.val<40 then (if t.val<39 then w38 else w39) else (if t.val<41 then w40 else w41))) else (if t.val<46 then (if t.val<44 then (if t.val<43 then w42 else w43) else (if t.val<45 then w44 else w45)) else (if t.val<48 then (if t.val<47 then w46 else w47) else (if t.val<49 then w48 else (if t.val<50 then w49 else w50))))) else (if t.val<59 then (if t.val<55 then (if t.val<53 then (if t.val<52 then w51 else w52) else (if t.val<54 then w53 else w54)) else (if t.val<57 then (if t.val<56 then w55 else w56) else (if t.val<58 then w57 else w58))) else (if t.val<63 then (if t.val<61 then (if t.val<60 then w59 else w60) else (if t.val<62 then w61 else w62)) else (if t.val<65 then (if t.val<64 then w63 else w64) else (if t.val<66 then w65 else (if t.val<67 then w66 else w67))))))) else (if t.val<102 then (if t.val<85 then (if t.val<76 then (if t.val<72 then (if t.val<70 then (if t.val<69 then w68 else w69) else (if t.val<71 then w70 else w71)) else (if t.val<74 then (if t.val<73 then w72 else w73) else (if t.val<75 then w74 else w75))) else (if t.val<80 then (if t.val<78 then (if t.val<77 then w76 else w77) else (if t.val<79 then w78 else w79)) else (if t.val<82 then (if t.val<81 then w80 else w81) else (if t.val<83 then w82 else (if t.val<84 then w83 else w84))))) else (if t.val<93 then (if t.val<89 then (if t.val<87 then (if t.val<86 then w85 else w86) else (if t.val<88 then w87 else w88)) else (if t.val<91 then (if t.val<90 then w89 else w90) else (if t.val<92 then w91 else w92))) else (if t.val<97 then (if t.val<95 then (if t.val<94 then w93 else w94) else (if t.val<96 then w95 else w96)) else (if t.val<99 then (if t.val<98 then w97 else w98) else (if t.val<100 then w99 else (if t.val<101 then w100 else w101)))))) else (if t.val<119 then (if t.val<110 then (if t.val<106 then (if t.val<104 then (if t.val<103 then w102 else w103) else (if t.val<105 then w104 else w105)) else (if t.val<108 then (if t.val<107 then w106 else w107) else (if t.val<109 then w108 else w109))) else (if t.val<114 then (if t.val<112 then (if t.val<111 then w110 else w111) else (if t.val<113 then w112 else w113)) else (if t.val<116 then (if t.val<115 then w114 else w115) else (if t.val<117 then w116 else (if t.val<118 then w117 else w118))))) else (if t.val<127 then (if t.val<123 then (if t.val<121 then (if t.val<120 then w119 else w120) else (if t.val<122 then w121 else w122)) else (if t.val<125 then (if t.val<124 then w123 else w124) else (if t.val<126 then w125 else w126))) else (if t.val<131 then (if t.val<129 then (if t.val<128 then w127 else w128) else (if t.val<130 then w129 else w130)) else (if t.val<133 then (if t.val<132 then w131 else w132) else (if t.val<134 then w133 else (if t.val<135 then w134 else w135))))))))
private def cornersOf (t : Fin 264) : I4 → Col := (if t.val<132 then (if t.val<66 then (if t.val<33 then (if t.val<16 then (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then ![v0,v1,v2,v3] else ![v0,v4,v2,v3]) else (if t.val<3 then ![v0,v1,v5,v3] else ![v0,v1,v2,v6])) else (if t.val<6 then (if t.val<5 then ![v0,v4,v7,v3] else ![v0,v4,v2,v6]) else (if t.val<7 then ![v0,v8,v5,v3] else ![v0,v1,v5,v9]))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then ![v0,v1,v10,v6] else ![v0,v8,v7,v3]) else (if t.val<11 then ![v0,v4,v7,v11] else ![v0,v4,v12,v6])) else (if t.val<14 then (if t.val<13 then ![v0,v8,v5,v9] else ![v0,v1,v13,v9]) else (if t.val<15 then ![v0,v14,v10,v6] else ![v0,v1,v10,v15])))) else (if t.val<24 then (if t.val<20 then (if t.val<18 then (if t.val<17 then ![v0,v8,v7,v11] else ![v0,v4,v16,v11]) else (if t.val<19 then ![v0,v14,v12,v6] else ![v0,v4,v12,v17])) else (if t.val<22 then (if t.val<21 then ![v0,v8,v18,v9] else ![v0,v19,v13,v9]) else (if t.val<23 then ![v0,v1,v13,v20] else ![v0,v14,v10,v15]))) else (if t.val<28 then (if t.val<26 then (if t.val<25 then ![v0,v1,v21,v15] else ![v0,v8,v22,v11]) else (if t.val<27 then ![v0,v23,v16,v11] else ![v0,v4,v16,v24])) else (if t.val<30 then (if t.val<29 then ![v0,v14,v12,v17] else ![v0,v4,v25,v17]) else (if t.val<31 then ![v0,v19,v18,v9] else (if t.val<32 then ![v0,v8,v18,v26] else ![v0,v19,v13,v20])))))) else (if t.val<49 then (if t.val<41 then (if t.val<37 then (if t.val<35 then (if t.val<34 then ![v0,v1,v21,v20] else ![v0,v14,v27,v15]) else (if t.val<36 then ![v0,v28,v21,v15] else ![v0,v23,v22,v11])) else (if t.val<39 then (if t.val<38 then ![v0,v8,v22,v29] else ![v0,v23,v16,v24]) else (if t.val<40 then ![v0,v4,v25,v24] else ![v0,v14,v30,v17]))) else (if t.val<45 then (if t.val<43 then (if t.val<42 then ![v0,v31,v25,v17] else ![v0,v19,v18,v26]) else (if t.val<44 then ![v0,v8,v32,v26] else ![v0,v19,v33,v20])) else (if t.val<47 then (if t.val<46 then ![v0,v28,v21,v20] else ![v0,v28,v27,v15]) else (if t.val<48 then ![v0,v14,v27,v34] else ![v0,v23,v22,v29])))) else (if t.val<57 then (if t.val<53 then (if t.val<51 then (if t.val<50 then ![v0,v8,v32,v29] else ![v0,v23,v35,v24]) else (if t.val<52 then ![v0,v31,v25,v24] else ![v0,v31,v30,v17])) else (if t.val<55 then (if t.val<54 then ![v0,v14,v30,v36] else ![v0,v19,v37,v26]) else (if t.val<56 then ![v0,v38,v32,v26] else ![v0,v28,v33,v20]))) else (if t.val<61 then (if t.val<59 then (if t.val<58 then ![v0,v19,v33,v39] else ![v0,v28,v27,v34]) else (if t.val<60 then ![v0,v14,v40,v34] else ![v0,v23,v41,v29])) else (if t.val<63 then (if t.val<62 then ![v0,v38,v32,v29] else ![v0,v31,v35,v24]) else (if t.val<64 then ![v0,v23,v35,v42] else (if t.val<65 then ![v0,v31,v30,v36] else ![v0,v14,v43,v36]))))))) else (if t.val<99 then (if t.val<82 then (if t.val<74 then (if t.val<70 then (if t.val<68 then (if t.val<67 then ![v0,v38,v37,v26] else ![v0,v19,v37,v44]) else (if t.val<69 then ![v0,v28,v33,v39] else ![v0,v19,v45,v39])) else (if t.val<72 then (if t.val<71 then ![v0,v28,v46,v34] else ![v0,v47,v40,v34]) else (if t.val<73 then ![v0,v14,v40,v48] else ![v0,v38,v41,v29]))) else (if t.val<78 then (if t.val<76 then (if t.val<75 then ![v0,v23,v41,v49] else ![v0,v31,v35,v42]) else (if t.val<77 then ![v0,v23,v50,v42] else ![v0,v31,v51,v36])) else (if t.val<80 then (if t.val<79 then ![v0,v52,v43,v36] else ![v0,v14,v43,v48]) else (if t.val<81 then ![v0,v38,v37,v44] else ![v0,v19,v53,v44])))) else (if t.val<90 then (if t.val<86 then (if t.val<84 then (if t.val<83 then ![v0,v28,v54,v39] else ![v0,v55,v45,v39]) else (if t.val<85 then ![v0,v19,v45,v56] else ![v0,v47,v46,v34])) else (if t.val<88 then (if t.val<87 then ![v0,v28,v46,v57] else ![v0,v47,v40,v48]) else (if t.val<89 then ![v0,v38,v41,v49] else ![v0,v23,v58,v49]))) else (if t.val<94 then (if t.val<92 then (if t.val<91 then ![v0,v31,v59,v42] else ![v0,v60,v50,v42]) else (if t.val<93 then ![v0,v23,v50,v61] else ![v0,v52,v51,v36])) else (if t.val<96 then (if t.val<95 then ![v0,v31,v51,v62] else ![v0,v52,v43,v48]) else (if t.val<97 then ![v0,v38,v63,v44] else (if t.val<98 then ![v0,v64,v53,v44] else ![v0,v19,v53,v56])))))) else (if t.val<115 then (if t.val<107 then (if t.val<103 then (if t.val<101 then (if t.val<100 then ![v0,v55,v54,v39] else ![v0,v28,v54,v65]) else (if t.val<102 then ![v0,v55,v45,v56] else ![v0,v47,v46,v57])) else (if t.val<105 then (if t.val<104 then ![v0,v28,v66,v57] else ![v0,v47,v67,v48]) else (if t.val<106 then ![v0,v38,v68,v49] else ![v0,v69,v58,v49]))) else (if t.val<111 then (if t.val<109 then (if t.val<108 then ![v0,v23,v58,v61] else ![v0,v60,v59,v42]) else (if t.val<110 then ![v0,v31,v59,v70] else ![v0,v60,v50,v61])) else (if t.val<113 then (if t.val<112 then ![v0,v52,v51,v62] else ![v0,v31,v71,v62]) else (if t.val<114 then ![v0,v52,v67,v48] else ![v0,v64,v63,v44])))) else (if t.val<123 then (if t.val<119 then (if t.val<117 then (if t.val<116 then ![v0,v38,v63,v72] else ![v0,v64,v53,v56]) else (if t.val<118 then ![v0,v55,v54,v65] else ![v0,v28,v66,v65])) else (if t.val<121 then (if t.val<120 then ![v0,v55,v73,v56] else ![v0,v47,v74,v57]) else (if t.val<122 then ![v0,v75,v66,v57] else ![v0,v47,v67,v76]))) else (if t.val<127 then (if t.val<125 then (if t.val<124 then ![v0,v69,v68,v49] else ![v0,v38,v68,v77]) else (if t.val<126 then ![v0,v69,v58,v61] else ![v0,v60,v59,v70])) else (if t.val<129 then (if t.val<128 then ![v0,v31,v71,v70] else ![v0,v60,v78,v61]) else (if t.val<130 then ![v0,v52,v79,v62] else (if t.val<131 then ![v0,v80,v71,v62] else ![v0,v52,v67,v76])))))))) else (if t.val<198 then (if t.val<165 then (if t.val<148 then (if t.val<140 then (if t.val<136 then (if t.val<134 then (if t.val<133 then ![v0,v64,v63,v72] else ![v0,v38,v81,v72]) else (if t.val<135 then ![v0,v64,v73,v56] else ![v0,v55,v82,v65])) else (if t.val<138 then (if t.val<137 then ![v0,v75,v66,v65] else ![v0,v55,v73,v83]) else (if t.val<139 then ![v0,v75,v74,v57] else ![v0,v47,v74,v84]))) else (if t.val<144 then (if t.val<142 then (if t.val<141 then ![v0,v47,v85,v76] else ![v0,v69,v68,v77]) else (if t.val<143 then ![v0,v38,v81,v77] else ![v0,v69,v78,v61])) else (if t.val<146 then (if t.val<145 then ![v0,v60,v86,v70] else ![v0,v80,v71,v70]) else (if t.val<147 then ![v0,v60,v78,v87] else ![v0,v80,v79,v62])))) else (if t.val<156 then (if t.val<152 then (if t.val<150 then (if t.val<149 then ![v0,v52,v79,v88] else ![v0,v52,v89,v76]) else (if t.val<151 then ![v0,v64,v90,v72] else ![v0,v91,v81,v72])) else (if t.val<154 then (if t.val<153 then ![v0,v64,v73,v83] else ![v0,v75,v82,v65]) else (if t.val<155 then ![v0,v55,v82,v92] else ![v0,v55,v93,v83]))) else (if t.val<160 then (if t.val<158 then (if t.val<157 then ![v0,v75,v74,v84] else ![v0,v47,v85,v84]) else (if t.val<159 then ![v0,v94,v85,v76] else ![v0,v69,v95,v77])) else (if t.val<162 then (if t.val<161 then ![v0,v91,v81,v77] else ![v0,v69,v78,v87]) else (if t.val<163 then ![v0,v80,v86,v70] else (if t.val<164 then ![v0,v60,v86,v96] else ![v0,v60,v97,v87])))))) else (if t.val<181 then (if t.val<173 then (if t.val<169 then (if t.val<167 then (if t.val<166 then ![v0,v80,v79,v88] else ![v0,v52,v89,v88]) else (if t.val<168 then ![v0,v94,v89,v76] else ![v0,v91,v90,v72])) else (if t.val<171 then (if t.val<170 then ![v0,v64,v90,v98] else ![v0,v64,v99,v83]) else (if t.val<172 then ![v0,v75,v82,v92] else ![v0,v55,v93,v92]))) else (if t.val<177 then (if t.val<175 then (if t.val<174 then ![v0,v100,v93,v83] else ![v0,v75,v101,v84]) else (if t.val<176 then ![v0,v94,v85,v84] else ![v0,v91,v95,v77])) else (if t.val<179 then (if t.val<178 then ![v0,v69,v95,v102] else ![v0,v69,v103,v87]) else (if t.val<180 then ![v0,v80,v86,v96] else ![v0,v60,v97,v96])))) else (if t.val<189 then (if t.val<185 then (if t.val<183 then (if t.val<182 then ![v0,v104,v97,v87] else ![v0,v80,v105,v88]) else (if t.val<184 then ![v0,v94,v89,v88] else ![v0,v91,v90,v98])) else (if t.val<187 then (if t.val<186 then ![v0,v64,v99,v98] else ![v0,v100,v99,v83]) else (if t.val<188 then ![v0,v75,v106,v92] else ![v0,v100,v93,v92]))) else (if t.val<193 then (if t.val<191 then (if t.val<190 then ![v0,v94,v101,v84] else ![v0,v75,v101,v107]) else (if t.val<192 then ![v0,v91,v95,v102] else ![v0,v69,v103,v102])) else (if t.val<195 then (if t.val<194 then ![v0,v104,v103,v87] else ![v0,v80,v108,v96]) else (if t.val<196 then ![v0,v104,v97,v96] else (if t.val<197 then ![v0,v94,v105,v88] else ![v0,v80,v105,v109]))))))) else (if t.val<231 then (if t.val<214 then (if t.val<206 then (if t.val<202 then (if t.val<200 then (if t.val<199 then ![v0,v91,v110,v98] else ![v0,v100,v99,v98]) else (if t.val<201 then ![v0,v100,v106,v92] else ![v0,v75,v106,v111])) else (if t.val<204 then (if t.val<203 then ![v0,v94,v101,v107] else ![v0,v75,v112,v107]) else (if t.val<205 then ![v0,v91,v113,v102] else ![v0,v104,v103,v102]))) else (if t.val<210 then (if t.val<208 then (if t.val<207 then ![v0,v104,v108,v96] else ![v0,v80,v108,v114]) else (if t.val<209 then ![v0,v94,v105,v109] else ![v0,v80,v115,v109])) else (if t.val<212 then (if t.val<211 then ![v0,v100,v110,v98] else ![v0,v91,v110,v116]) else (if t.val<213 then ![v0,v100,v106,v111] else ![v0,v75,v112,v111])))) else (if t.val<222 then (if t.val<218 then (if t.val<216 then (if t.val<215 then ![v0,v94,v117,v107] else ![v0,v118,v112,v107]) else (if t.val<217 then ![v0,v104,v113,v102] else ![v0,v91,v113,v119])) else (if t.val<220 then (if t.val<219 then ![v0,v104,v108,v114] else ![v0,v80,v115,v114]) else (if t.val<221 then ![v0,v94,v120,v109] else ![v0,v121,v115,v109]))) else (if t.val<226 then (if t.val<224 then (if t.val<223 then ![v0,v100,v110,v116] else ![v0,v91,v122,v116]) else (if t.val<225 then ![v0,v100,v123,v111] else ![v0,v118,v112,v111])) else (if t.val<228 then (if t.val<227 then ![v0,v118,v117,v107] else ![v0,v94,v117,v124]) else (if t.val<229 then ![v0,v104,v113,v119] else (if t.val<230 then ![v0,v91,v122,v119] else ![v0,v104,v125,v114])))))) else (if t.val<247 then (if t.val<239 then (if t.val<235 then (if t.val<233 then (if t.val<232 then ![v0,v121,v115,v114] else ![v0,v121,v120,v109]) else (if t.val<234 then ![v0,v94,v120,v124] else ![v0,v100,v126,v116])) else (if t.val<237 then (if t.val<236 then ![v0,v127,v122,v116] else ![v0,v118,v123,v111]) else (if t.val<238 then ![v0,v100,v123,v128] else ![v0,v118,v117,v124]))) else (if t.val<243 then (if t.val<241 then (if t.val<240 then ![v0,v104,v129,v119] else ![v0,v127,v122,v119]) else (if t.val<242 then ![v0,v121,v125,v114] else ![v0,v104,v125,v130])) else (if t.val<245 then (if t.val<244 then ![v0,v121,v120,v124] else ![v0,v127,v126,v116]) else (if t.val<246 then ![v0,v100,v126,v128] else ![v0,v118,v123,v128])))) else (if t.val<255 then (if t.val<251 then (if t.val<249 then (if t.val<248 then ![v0,v118,v131,v124] else ![v0,v127,v129,v119]) else (if t.val<250 then ![v0,v104,v129,v130] else ![v0,v121,v125,v130])) else (if t.val<253 then (if t.val<252 then ![v0,v121,v131,v124] else ![v0,v127,v126,v128]) else (if t.val<254 then ![v0,v118,v132,v128] else ![v0,v118,v131,v133]))) else (if t.val<259 then (if t.val<257 then (if t.val<256 then ![v0,v127,v129,v130] else ![v0,v121,v134,v130]) else (if t.val<258 then ![v0,v121,v131,v133] else ![v0,v127,v132,v128])) else (if t.val<261 then (if t.val<260 then ![v0,v118,v132,v133] else ![v0,v127,v134,v130]) else (if t.val<262 then ![v0,v121,v134,v133] else (if t.val<263 then ![v0,v127,v132,v133] else ![v0,v127,v134,v133])))))))))
private def plus (t : Fin 264) : ℕ := (if t.val<132 then (if t.val<66 then (if t.val<33 then (if t.val<16 then (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 7 else 14) else (if t.val<3 then 25 else 35)) else (if t.val<6 then (if t.val<5 then 70 else 170) else (if t.val<7 then 17 else 265))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 643 else 64) else (if t.val<11 then 1030 else 2090)) else (if t.val<14 then (if t.val<13 then 4353 else 12297) else (if t.val<15 then 515 else 16515)))) else (if t.val<24 then (if t.val<20 then (if t.val<18 then (if t.val<17 then 33792 else 98310) else (if t.val<19 then 2570 else 131114)) else (if t.val<22 then (if t.val<21 then 262401 else 8201) else (if t.val<23 then 528393 else 1067011))) else (if t.val<28 then (if t.val<26 then (if t.val<25 then 2097283 else 4195328) else (if t.val<27 then 65542 else 8421382)) else (if t.val<30 then (if t.val<29 then 17957386 else 33554474) else (if t.val<31 then 270337 else (if t.val<32 then 67109121 else 135004169)))))) else (if t.val<49 then (if t.val<41 then (if t.val<37 then (if t.val<35 then (if t.val<34 then 2101257 else 285231107) else (if t.val<36 then 805306499 else 4259840)) else (if t.val<39 then (if t.val<38 then 1073742848 else 2160066566) else (if t.val<40 then 33587202 else 269615626))) else (if t.val<45 then (if t.val<43 then (if t.val<42 then 4563402794 else 8791269377) else (if t.val<44 then 17179869441 else 42950459401)) else (if t.val<47 then (if t.val<46 then 103079219209 else 268437507) else (if t.val<48 then 16795651 else 140660244480)))) else (if t.val<57 then (if t.val<53 then (if t.val<51 then (if t.val<50 then 17179870208 else 412329443334) else (if t.val<52 then 824633753602 else 268435978)) else (if t.val<55 then (if t.val<54 then 1180170 else 34561073153) else (if t.val<56 then 1133871366401 else 34360000521))) else (if t.val<61 then (if t.val<59 then (if t.val<58 then 8590721033 else 2199023257603) else (if t.val<60 then 4398046529539 else 278099197952)) else (if t.val<63 then (if t.val<62 then 9070970930176 else 274882101250) else (if t.val<64 then 137451536390 else (if t.val<65 then 21990232556042 else 35184372220426))))))) else (if t.val<99 then (if t.val<82 then (if t.val<74 then (if t.val<70 then (if t.val<68 then (if t.val<67 then 34359746561 else 201334785) else (if t.val<69 then 70368744439817 else 140737489141769)) else (if t.val<72 then (if t.val<71 then 879609302222851 else 18435) else (if t.val<73 then 4398046527491 else 274877972480))) else (if t.val<78 then (if t.val<76 then (if t.val<75 then 3221291008 else 1125899911036930) else (if t.val<77 then 2251799826268166 else 13515196928623114)) else (if t.val<80 then (if t.val<79 then 131594 else 39582418599946) else (if t.val<81 then 18155135997845505 else 36028797086081025)))) else (if t.val<90 then (if t.val<86 then (if t.val<84 then (if t.val<83 then 252201579133009929 else 786441) else (if t.val<85 then 140737488879625 else 598134325512195)) else (if t.val<88 then (if t.val<87 then 288547035500513283 else 35184372105219) else (if t.val<89 then 578712552117174272 else 1152921505680654336))) else (if t.val<94 then (if t.val<92 then (if t.val<91 then 8070450532252123138 else 12582918) else (if t.val<93 then 2251799822073862 else 9011597301252618)) else (if t.val<96 then (if t.val<95 then 9227880034528657930 else 4398046511114) else (if t.val<97 then 55340372958617018369 else (if t.val<98 then 67117057 else 36169534507319297)))))) else (if t.val<115 then (if t.val<107 then (if t.val<103 then (if t.val<101 then (if t.val<100 then 180143985095081993 else 73895062685895360521) else (if t.val<102 then 36028797019488265 else 147862218150200215555)) else (if t.val<105 then (if t.val<104 then 147574269249025214467 else 147574515539629850627) else (if t.val<106 then 1033019919927548641280 else 1073807360))) else (if t.val<111 then (if t.val<109 then (if t.val<108 then 1155173304420532224 else 5764607523038429186) else (if t.val<110 then 1331624337820912451586 else 1152921504615235590)) else (if t.val<113 then (if t.val<112 then 156797329024577700362 else 147578460587350295050) else (if t.val<114 then 147583522738884706314 else 36893628884907466753)))) else (if t.val<123 then (if t.val<119 then (if t.val<117 then (if t.val<116 then 2527204078835696934913 else 140737488355329) else (if t.val<118 then 221396957681533845513 else 147682038980733566985)) else (if t.val<121 then (if t.val<120 then 147718067777752793097 else 288265560523802627) else (if t.val<122 then 316659348801539 else 562949953437699))) else (if t.val<127 then (if t.val<125 then (if t.val<124 then 737872014748195815424 else 5165090592438488203264) else (if t.val<126 then 2251799813685248 else 148726874094287454210)) else (if t.val<129 then (if t.val<128 then 151032717103501148162 else 152185638608112189446) else (if t.val<130 then 9223376434901287434 else (if t.val<131 then 4507997673882122 else 9570149208293386)))))))) else (if t.val<198 then (if t.val<165 then (if t.val<148 then (if t.val<140 then (if t.val<136 then (if t.val<134 then (if t.val<133 then 147574093327164776449 else 166020837400874328065) else (if t.val<135 then 184611555925238480897 else 73823005091857432585)) else (if t.val<138 then (if t.val<137 then 108086391057154057 else 144115188076380169) else (if t.val<139 then 35184372090883 else 9445030203314696880131))) else (if t.val<144 then (if t.val<142 then (if t.val<141 then 18889474938677835612163 else 147576204389490163712) else (if t.val<143 then 442724109568842989568 else 152185638609177542656)) else (if t.val<146 then (if t.val<145 then 1181744542222022344706 else 3458764513824735234) else (if t.val<147 then 4611686018435776518 else 4398046511626)))) else (if t.val<156 then (if t.val<152 then (if t.val<150 then (if t.val<149 then 9223934986808197130 else 75557864288864276971530) else (if t.val<151 then 2361183382172310970369 else 18446884811197915137)) else (if t.val<154 then (if t.val<153 then 37037603335562067969 else 36028797019226121) else (if t.val<155 then 151226407916270904147977 else 302268348391804713304073))) else (if t.val<160 then (if t.val<158 then (if t.val<157 then 604462918814513842094083 else 297237575406452739) else (if t.val<159 then 18889465931478580871171 else 4722368734669458964480)) else (if t.val<162 then (if t.val<161 then 295150156979166576640 else 594907496378206781440) else (if t.val<163 then 1152921504611041282 else (if t.val<164 then 1210696707045705291661314 else 2418441935039617063452678)))))) else (if t.val<181 then (if t.val<173 then (if t.val<169 then (if t.val<167 then (if t.val<166 then 4835703279021466652246026 else 37788155797943969906698) else (if t.val<168 then 94447329657392904405002 else 140737488363521)) else (if t.val<171 then (if t.val<170 then 2361327356622898462721 else 19342813257949254938263553) else (if t.val<172 then 38685663121156281009700873 else 110680464442257309705))) else (if t.val<177 then (if t.val<175 then (if t.val<174 then 302231454903657294200841 else 77380697188302006471622659) else (if t.val<176 then 232189315517965092018716675 else 2251799813750784)) else (if t.val<179 then (if t.val<178 then 309489736799513956797382656 else 618970024254376156950691840) else (if t.val<180 then 1237940629581190633604775938 else 1770887431076116955138)))) else (if t.val<189 then (if t.val<185 then (if t.val<183 then (if t.val<182 then 2417851639229258357800966 else 77390141921267745762050058) else (if t.val<184 then 2553270229715400332415074314 else 4951760157285636287672352769)) else (if t.val<187 then (if t.val<186 then 9673767884273656296112129 else 19645044568737724156084225) else (if t.val<188 then 9903671430010494027839832073 else 29729903829749936959212486665))) else (if t.val<193 then (if t.val<191 then (if t.val<190 then 77446810319062181504614403 else 39614090701865134536062402563) else (if t.val<192 then 79228162518876023611971338240 else 4726978168888072601600)) else (if t.val<195 then (if t.val<194 then 621387871281919396872716288 else 158457533954348289816262606850) else (if t.val<196 then 475987946285820336416124567554 else (if t.val<197 then 77427920853130702923759626 else 633825319003580632226932457482))))))) else (if t.val<231 then (if t.val<214 then (if t.val<206 then (if t.val<202 then (if t.val<200 then (if t.val<199 then 9903822545737945856486670337 else 1277554425135150588788012482561) else (if t.val<201 then 9922863127396876265988292617 else 2535301351572186254822053249033)) else (if t.val<204 then (if t.val<203 then 2475955636434486464121667587 else 5070602410357650571726103248899) else (if t.val<205 then 158768227889989249514162094080 else 10299663549428369599288708169728))) else (if t.val<210 then (if t.val<208 then (if t.val<207 then 159075295048171365324537462786 else 20282410812577490038576425992194) else (if t.val<209 then 154799173308466970104954890 else 40564819226192806779373083426826)) else (if t.val<212 then (if t.val<211 then 9913493952294862889884319745 else 81129638716838136599446298820609) else (if t.val<213 then 1267669943041343235563498504201 else 5070602552028645057815459659785)))) else (if t.val<222 then (if t.val<218 then (if t.val<216 then (if t.val<215 then 162259276904771227117492333707267 else 9444732965739290427395) else (if t.val<217 then 158458742880167904445437313024 else 324518865561288187357483094769664)) else (if t.val<220 then (if t.val<219 then 10141823771845477902111075205122 else 40564820416229160462523677278210) else (if t.val<221 then 649037107373521851360747783716874 else 18889465931478580854794))) else (if t.val<226 then (if t.val<224 then (if t.val<223 then 19817014266577905089077313537 else 1298074214935938362036281375981569) else (if t.val<225 then 2596148448610226928099314959908873 else 151115727451828646838281)) else (if t.val<228 then (if t.val<227 then 75557863725914323419139 else 162259276829213363391578010288131) else (if t.val<229 then 316915067908696579632525213696 else (if t.val<230 then 1298074526536568367706951156498432 else 5192297477504847271220633778782210)))))) else (if t.val<247 then (if t.val<239 then (if t.val<235 then (if t.val<233 then (if t.val<232 then 1208925819614629174706178 else 56668397794435742564362) else (if t.val<234 then 811296384146066816957890051440650 else 10384593727043293268881683349766145)) else (if t.val<237 then (if t.val<236 then 302231454903657293676545 else 19342813113834066795298825) else (if t.val<238 then 2596148429267413814265248164610057 else 649037107316853453566312041152515))) else (if t.val<243 then (if t.val<241 then (if t.val<240 then 20769187436557162153351243666292736 else 311902861460574327074193408) else (if t.val<242 then 618970019642690137449562114 else 5192296858534827628530496329220098)) else (if t.val<245 then (if t.val<244 then 162259276829213363391578010288138 else 9973638011820690691325953) else (if t.val<246 then 12980742146337069071326240823050241 else 10384593717069655257060992658440201)))) else (if t.val<255 then (if t.val<251 then (if t.val<249 then (if t.val<248 then 41538374868278621028243970633760771 else 2417851639229258349412352) else (if t.val<250 then 25961484292674138142652481646100480 else 20769187434139310514121985316880386)) else (if t.val<253 then (if t.val<252 then 41538374868278621028243970633760778 else 2596148429267413814265248164610049) else (if t.val<254 then 83076749736557242056487941267521545 else 3))) else (if t.val<259 then (if t.val<257 then (if t.val<256 then 5192296858534827628530496329220096 else 2) else (if t.val<258 then 10 else 83076749736557242056487941267521537)) else (if t.val<261 then (if t.val<260 then 9 else 0) else (if t.val<262 then 166153499473114484112975882535043074 else (if t.val<263 then 1 else 166153499473114484112975882535043072)))))))))
private def minus (t : Fin 264) : ℕ := (if t.val<132 then (if t.val<66 then (if t.val<33 then (if t.val<16 then (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 0 else 1) else (if t.val<3 then 2 else 4)) else (if t.val<6 then (if t.val<5 then 9 else 5) else (if t.val<7 then 10 else 18))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 36 else 3) else (if t.val<11 then 73 else 133)) else (if t.val<14 then (if t.val<13 then 26 else 274) else (if t.val<15 then 164 else 548)))) else (if t.val<24 then (if t.val<20 then (if t.val<18 then (if t.val<17 then 67 else 1097) else (if t.val<19 then 37 else 2181)) else (if t.val<22 then (if t.val<21 then 4122 else 4370) else (if t.val<23 then 8466 else 676))) else (if t.val<28 then (if t.val<26 then (if t.val<25 then 16932 else 32835) else (if t.val<27 then 33865 else 66633)) else (if t.val<30 then (if t.val<29 then 2085 else 133253) else (if t.val<31 then 282 else (if t.val<32 then 266266 else 12562)))))) else (if t.val<49 then (if t.val<41 then (if t.val<37 then (if t.val<35 then (if t.val<34 then 532754 else 1049252) else (if t.val<36 then 2114084 else 1091)) else (if t.val<39 then (if t.val<38 then 4227139 else 99401) else (if t.val<40 then 8455241 else 16779301))) else (if t.val<45 then (if t.val<43 then (if t.val<42 then 33687685 else 262426) else (if t.val<44 then 67375130 else 134230290)) else (if t.val<47 then (if t.val<46 then 2629906 else 538984996) else (if t.val<48 then 269484708 else 4195395)))) else (if t.val<57 then (if t.val<53 then (if t.val<51 then (if t.val<50 then 1077968963 else 2147583049) else (if t.val<52 then 42009673 else 4328654981)) else (if t.val<55 then (if t.val<54 then 285214757 else 8590197018) else (if t.val<56 then 17247244314 else 68722106642))) else (if t.val<61 then (if t.val<59 then (if t.val<58 then 34493968658 else 270549540) else (if t.val<60 then 17826468 else 137443148867)) else (if t.val<63 then (if t.val<62 then 18257838147 else 549797823561) else (if t.val<64 then 277025489993 else (if t.val<65 then 302123141 else 1050661))))))) else (if t.val<99 then (if t.val<82 then (if t.val<74 then (if t.val<70 then (if t.val<68 then (if t.val<67 then 1116758872090 else 42949935386) else (if t.val<69 then 34362368274 else 8724164882)) else (if t.val<72 then (if t.val<71 then 2199293805092 else 4398064337572) else (if t.val<73 then 2724 else 8814350860355))) else (if t.val<78 then (if t.val<76 then (if t.val<75 then 412321055811 else 274919916617) else (if t.val<77 then 139586536521 else 17592488167557)) else (if t.val<80 then (if t.val<79 then 35184373139493 else 549) else (if t.val<81 then 51606982682 else 134480154)))) else (if t.val<90 then (if t.val<86 then (if t.val<84 then (if t.val<83 then 70403106545938 else 140746212520210) else (if t.val<85 then 274706 else 283674268418724)) else (if t.val<88 then (if t.val<87 then 565149247226404 else 4398046513828) else (if t.val<89 then 293135745091 else 2151679043))) else (if t.val<94 then (if t.val<92 then (if t.val<91 then 1126174826759241 else 2251939400221769) else (if t.val<93 then 4293705 else 4521192081983525)) else (if t.val<96 then (if t.val<95 then 9024791742908549 else 35184372089381) else (if t.val<97 then 18014450116464666 else (if t.val<98 then 36028797153444122 else 8474)))))) else (if t.val<115 then (if t.val<107 then (if t.val<103 then (if t.val<101 then (if t.val<100 then 72127997142380818 else 144185591182401810) else (if t.val<102 then 140737488630034 else 846624221840036)) else (if t.val<105 then (if t.val<104 then 288795525398938148 else 39582418602660) else (if t.val<106 then 576461045439168579 else 1152921506758526019))) else (if t.val<111 then (if t.val<109 then (if t.val<108 then 66627 else 2306969184006931529) else (if t.val<110 then 4612812193245691917 else 2251799817978953)) else (if t.val<113 then (if t.val<112 then 13528391336724517 else 9232396828597684357) else (if t.val<114 then 4398046511653 else 18464758506646143258)))) else (if t.val<123 then (if t.val<119 then (if t.val<117 then (if t.val<116 then 36911502597535567898 else 36028797018972442) else (if t.val<118 then 216243185218236690 else 73931161886020608274)) else (if t.val<121 then (if t.val<120 then 36169534507594002 else 147574799213898252964) else (if t.val<122 then 147862748115075351076 else 147573992172095015588))) else (if t.val<127 then (if t.val<125 then (if t.val<124 then 295724366207612093507 else 590872271404144820291) else (if t.val<126 then 1152921504606913603 else 6918655202434319433)) else (if t.val<129 then (if t.val<128 then 1185204432910656995341 else 1155173304424825929) else (if t.val<130 then 147587480981013137445 else (if t.val<131 then 156806349418274097285 else 147573956987722924581)))))))) else (if t.val<198 then (if t.val<165 then (if t.val<148 then (if t.val<140 then (if t.val<136 then (if t.val<134 then (if t.val<133 then 55358246654065246490 else 2398094744032358174746) else (if t.val<135 then 140737488363802 else 147790195774894649618)) else (if t.val<138 then (if t.val<137 then 221505114475697021202 else 147610122124184006930) else (if t.val<139 then 289077000373551780 else 37383663796900))) else (if t.val<144 then (if t.val<142 then (if t.val<141 then 602532372023972 else 886020176566317745219) else (if t.val<143 then 5313238754273790033987 else 2251799813751875)) else (if t.val<146 then (if t.val<145 then 154492607792110732361 else 152186764782922104845) else (if t.val<147 then 148729125894101238857 else 9236900428191500325)))) else (if t.val<156 then (if t.val<152 then (if t.val<150 then (if t.val<149 then 37778931867355476789285 else 9011597301252645) else (if t.val<151 then 202932199243741659418 else 184485455187211980826)) else (if t.val<154 then (if t.val<153 then 147574093327164776730 else 74003219480056443154) else (if t.val<155 then 36099200123416850 else 180284722583449874))) else (if t.val<160 then (if t.val<158 then (if t.val<157 then 288267759815508644 else 28334199499750243306148) else (if t.val<159 then 9609731626764964 else 443298318797288506435)) else (if t.val<162 then (if t.val<161 then 148150413635115581507 else 147576204389490164803) else (if t.val<163 then 1335084228509513580557 else (if t.val<164 then 1154047679400084553 else 5766859322852213833)))))) else (if t.val<181 then (if t.val<173 then (if t.val<169 then (if t.val<167 then (if t.val<166 then 9223376435169855525 else 75557872737511624671781) else (if t.val<168 then 567347999932965 else 2564115440678564266266)) else (if t.val<171 then (if t.val<170 then 9671406557057805313114394 else 36893628884907467034) else (if t.val<172 then 73823075494961623314 else 453347362640208523964690))) else (if t.val<177 then (if t.val<175 then (if t.val<174 then 37073772870002553106 else 604463198075074402861732) else (if t.val<176 then 18889475541210207619748 else 5165664801666933720131)) else (if t.val<179 then (if t.val<178 then 2252075769529411 else 737872014748195816515) else (if t.val<180 then 1181745668396802932749 else 3626783225703210376332361)))) else (if t.val<189 then (if t.val<185 then (if t.val<183 then (if t.val<182 then 596062669681557865545 else 4873491433697909030389797) else (if t.val<184 then 75557864293262323352101 else 2361183382206738071834)) else (if t.val<187 then (if t.val<186 then 19342850007462951702765850 else 144255925564219674) else (if t.val<188 then 38685700050743628552220946 else 302268528676527296229650))) else (if t.val<193 then (if t.val<191 then (if t.val<190 then 154770839119179483860437668 else 77975715653411341584056996) else (if t.val<192 then 4722368734945414743107 else 928455767336049954370159683)) else (if t.val<195 then (if t.val<194 then 4613937818241139779 else 1237941221031048671702056973) else (if t.val<196 then 2418447701898939907277897 else (if t.val<197 then 2475955636435053812121600549 else 82244743889034176211585061))))))) else (if t.val<231 then (if t.val<214 then (if t.val<206 then (if t.val<202 then (if t.val<200 then (if t.val<199 then 4961433924881820339732218138 else 19342813258089992359518490) else (if t.val<201 then 19807494012822212754329055506 else 9942206014333785827745214738)) else (if t.val<204 then (if t.val<203 then 77399586663843216679242404 else 39692056972785580138356032164) else (if t.val<205 then 79228167236633072538958693443 else 618970024256627955690701891))) else (if t.val<210 then (if t.val<208 then (if t.val<207 then 316916277430578863943257785417 else 159694266249559723858789957645) else (if t.val<209 then 77446810319629529504547365 else 633907544858003734924563187749)) else (if t.val<212 then (if t.val<211 then 1267669943041487491489062723866 else 14864954239164862538925211930) else (if t.val<213 then 9903973698539170555136061714 else 2545243406470792588821151625490)))) else (if t.val<222 then (if t.val<218 then (if t.val<216 then (if t.val<215 then 2553279665234603766477490852 else 5110293853422514155633684529828) else (if t.val<217 then 10142133256859913184998041125955 else 237684492265161747726046594115)) else (if t.val<220 then (if t.val<219 then 158459952402050188756169884745 else 20442103869901230147806041243661) else (if t.val<221 then 232189315230302063866937893 else 41198721916448843315215465580581))) else (if t.val<226 then (if t.val<224 then (if t.val<223 then 9922863127541132191552512282 else 81144503368845846558327930355994) else (if t.val<225 then 1277554573926768572051839267090 else 7615807121720589038526954746130)) else (if t.val<228 then (if t.val<227 then 162261830089989419691709686631076 else 103892072232863821466276) else (if t.val<229 then 159384780062606648211503383619 else (if t.val<230 then 324756238150691888530882067170371 else 10299664754227885400729795527753)))))) else (if t.val<247 then (if t.val<239 then (if t.val<235 then (if t.val<233 then (if t.val<232 then 61005685136574989805066939039757 else 649037339430620043514498439578149) else (if t.val<234 then 18889466498826580787749 else 29729903756107216589938499866)) else (if t.val<237 then (if t.val<236 then 1379213766240034573043605669413146 else 2597425983539182734625214965756178) else (if t.val<238 then 19796197369962422738366738 else 162259276914215969090430878894756))) else (if t.val<243 then (if t.val<241 then (if t.val<240 then 476297430119663998585679184963 else 1622751224617166776529061387699267) else (if t.val<242 then 5202596520872378699463362338652173 else 622597393164203706531546185)) else (if t.val<245 then (if t.val<244 then 649037107335742920065138622071333 else 10384623427632959433684950691356954) else (if t.val<246 then 302231599159582857896218 else 2596148448761379549039291026649362)))) else (if t.val<255 then (if t.val<251 then (if t.val<249 then (if t.val<248 then 811296384231069710887119071759012 else 20769663112604132901913304265458755) else (if t.val<250 then 2417856253167076590552131 else 5192297478714363386645621671822409)) else (if t.val<253 then (if t.val<252 then 162259276848102829890404591206949 else 10384593717371886856220575583445274) else (if t.val<254 then 12980742165831108593076578523296018 else 42349671252509690739131089705519780))) else (if t.val<259 then (if t.val<257 then (if t.val<256 then 20769187436557166767289062981174339 else 192114984385969338605364206935049289) else (if t.val<258 then 41700634145126723858134375224967717 else 2596148429569645413424831089615130)) else (if t.val<261 then (if t.val<260 then 96057491902388350649564519790817554 else 171345796334067167994673456528557123) else (if t.val<262 then 25961484912854854492388324391550989 else (if t.val<263 then 85672898166126887469912772357136666 else 5192296860952683881697573993514051)))))))))
def bank : Bank (Fin 264) 136 := ⟨wallRow,cornersOf,plus,minus⟩

private abbrev signs (t : Fin 264) := ∀ w : Fin 136, ((bank.plus t).testBit w.val → ∀ j,nonnegative true (zdot true (bank.row w) (bank.point t j))) ∧ ((bank.minus t).testBit w.val → ∀ j,nonnegative true (zscale (-1) (zdot true (bank.row w) (bank.point t j))))
private theorem signsB0 : block signs 0 := by decide
private theorem signsB1 : block signs 1 := by decide
private theorem signsB2 : block signs 2 := by decide
private theorem signsB3 : block signs 3 := by decide
private theorem signsB4 : block signs 4 := by decide
private theorem signsB5 : block signs 5 := by decide
private theorem signsB6 : block signs 6 := by decide
private theorem signsB7 : block signs 7 := by decide
private theorem signsB8 : block signs 8 := by decide
private theorem signsB9 : block signs 9 := by decide
private theorem signsB10 : block signs 10 := by decide
private theorem signsB11 : block signs 11 := by decide
private theorem signsB12 : block signs 12 := by decide
private theorem signsB13 : block signs 13 := by decide
private theorem signsB14 : block signs 14 := by decide
private theorem signsB15 : block signs 15 := by decide
private theorem signsB16 : block signs 16 := by decide
private theorem signsB17 : block signs 17 := by decide
private theorem signsB18 : block signs 18 := by decide
private theorem signsB19 : block signs 19 := by decide
private theorem signsB20 : block signs 20 := by decide
private theorem signsB21 : block signs 21 := by decide
private theorem signsB22 : block signs 22 := by decide
private theorem signsB23 : block signs 23 := by decide
private theorem signsB24 : block signs 24 := by decide
private theorem signsB25 : block signs 25 := by decide
private theorem signsB26 : block signs 26 := by decide
private theorem signsB27 : block signs 27 := by decide
private theorem signsB28 : block signs 28 := by decide
private theorem signsB29 : block signs 29 := by decide
private theorem signsB30 : block signs 30 := by decide
private theorem signsB31 : block signs 31 := by decide
private theorem signsB32 : block signs 32 := by decide
private theorem signsB33 : block signs 33 := by decide
private theorem signsB34 : block signs 34 := by decide
private theorem signsB35 : block signs 35 := by decide
private theorem signsB36 : block signs 36 := by decide
private theorem signsB37 : block signs 37 := by decide
private theorem signsB38 : block signs 38 := by decide
private theorem signsB39 : block signs 39 := by decide
private theorem signsB40 : block signs 40 := by decide
private theorem signsB41 : block signs 41 := by decide
private theorem signsB42 : block signs 42 := by decide
private theorem signsB43 : block signs 43 := by decide
private theorem signsB44 : block signs 44 := by decide
private theorem signsB45 : block signs 45 := by decide
private theorem signsB46 : block signs 46 := by decide
private theorem signsB47 : block signs 47 := by decide
private theorem signsB48 : block signs 48 := by decide
private theorem signsB49 : block signs 49 := by decide
private theorem signsB50 : block signs 50 := by decide
private theorem signsB51 : block signs 51 := by decide
private theorem signsB52 : block signs 52 := by decide
private theorem signsB53 : block signs 53 := by decide
private theorem signsB54 : block signs 54 := by decide
private theorem signsB55 : block signs 55 := by decide
private theorem signsB56 : block signs 56 := by decide
private theorem signsB57 : block signs 57 := by decide
private theorem signsB58 : block signs 58 := by decide
private theorem signsB59 : block signs 59 := by decide
private theorem signsB60 : block signs 60 := by decide
private theorem signsB61 : block signs 61 := by decide
private theorem signsB62 : block signs 62 := by decide
private theorem signsB63 : block signs 63 := by decide
private theorem signsB64 : block signs 64 := by decide
private theorem signsB65 : block signs 65 := by decide
private theorem signsAll : ∀ t,signs t := by
  refine from_blocks (k:=66) signs (by decide) ?_
  intro i; fin_cases i
  · exact signsB0
  · exact signsB1
  · exact signsB2
  · exact signsB3
  · exact signsB4
  · exact signsB5
  · exact signsB6
  · exact signsB7
  · exact signsB8
  · exact signsB9
  · exact signsB10
  · exact signsB11
  · exact signsB12
  · exact signsB13
  · exact signsB14
  · exact signsB15
  · exact signsB16
  · exact signsB17
  · exact signsB18
  · exact signsB19
  · exact signsB20
  · exact signsB21
  · exact signsB22
  · exact signsB23
  · exact signsB24
  · exact signsB25
  · exact signsB26
  · exact signsB27
  · exact signsB28
  · exact signsB29
  · exact signsB30
  · exact signsB31
  · exact signsB32
  · exact signsB33
  · exact signsB34
  · exact signsB35
  · exact signsB36
  · exact signsB37
  · exact signsB38
  · exact signsB39
  · exact signsB40
  · exact signsB41
  · exact signsB42
  · exact signsB43
  · exact signsB44
  · exact signsB45
  · exact signsB46
  · exact signsB47
  · exact signsB48
  · exact signsB49
  · exact signsB50
  · exact signsB51
  · exact signsB52
  · exact signsB53
  · exact signsB54
  · exact signsB55
  · exact signsB56
  · exact signsB57
  · exact signsB58
  · exact signsB59
  · exact signsB60
  · exact signsB61
  · exact signsB62
  · exact signsB63
  · exact signsB64
  · exact signsB65

private abbrev masks (t : Fin 264) := ∀ u : Fin 264, t≠u → bank.overlap t u
private theorem masksB0 : block masks 0 := by decide
private theorem masksB1 : block masks 1 := by decide
private theorem masksB2 : block masks 2 := by decide
private theorem masksB3 : block masks 3 := by decide
private theorem masksB4 : block masks 4 := by decide
private theorem masksB5 : block masks 5 := by decide
private theorem masksB6 : block masks 6 := by decide
private theorem masksB7 : block masks 7 := by decide
private theorem masksB8 : block masks 8 := by decide
private theorem masksB9 : block masks 9 := by decide
private theorem masksB10 : block masks 10 := by decide
private theorem masksB11 : block masks 11 := by decide
private theorem masksB12 : block masks 12 := by decide
private theorem masksB13 : block masks 13 := by decide
private theorem masksB14 : block masks 14 := by decide
private theorem masksB15 : block masks 15 := by decide
private theorem masksB16 : block masks 16 := by decide
private theorem masksB17 : block masks 17 := by decide
private theorem masksB18 : block masks 18 := by decide
private theorem masksB19 : block masks 19 := by decide
private theorem masksB20 : block masks 20 := by decide
private theorem masksB21 : block masks 21 := by decide
private theorem masksB22 : block masks 22 := by decide
private theorem masksB23 : block masks 23 := by decide
private theorem masksB24 : block masks 24 := by decide
private theorem masksB25 : block masks 25 := by decide
private theorem masksB26 : block masks 26 := by decide
private theorem masksB27 : block masks 27 := by decide
private theorem masksB28 : block masks 28 := by decide
private theorem masksB29 : block masks 29 := by decide
private theorem masksB30 : block masks 30 := by decide
private theorem masksB31 : block masks 31 := by decide
private theorem masksB32 : block masks 32 := by decide
private theorem masksB33 : block masks 33 := by decide
private theorem masksB34 : block masks 34 := by decide
private theorem masksB35 : block masks 35 := by decide
private theorem masksB36 : block masks 36 := by decide
private theorem masksB37 : block masks 37 := by decide
private theorem masksB38 : block masks 38 := by decide
private theorem masksB39 : block masks 39 := by decide
private theorem masksB40 : block masks 40 := by decide
private theorem masksB41 : block masks 41 := by decide
private theorem masksB42 : block masks 42 := by decide
private theorem masksB43 : block masks 43 := by decide
private theorem masksB44 : block masks 44 := by decide
private theorem masksB45 : block masks 45 := by decide
private theorem masksB46 : block masks 46 := by decide
private theorem masksB47 : block masks 47 := by decide
private theorem masksB48 : block masks 48 := by decide
private theorem masksB49 : block masks 49 := by decide
private theorem masksB50 : block masks 50 := by decide
private theorem masksB51 : block masks 51 := by decide
private theorem masksB52 : block masks 52 := by decide
private theorem masksB53 : block masks 53 := by decide
private theorem masksB54 : block masks 54 := by decide
private theorem masksB55 : block masks 55 := by decide
private theorem masksB56 : block masks 56 := by decide
private theorem masksB57 : block masks 57 := by decide
private theorem masksB58 : block masks 58 := by decide
private theorem masksB59 : block masks 59 := by decide
private theorem masksB60 : block masks 60 := by decide
private theorem masksB61 : block masks 61 := by decide
private theorem masksB62 : block masks 62 := by decide
private theorem masksB63 : block masks 63 := by decide
private theorem masksB64 : block masks 64 := by decide
private theorem masksB65 : block masks 65 := by decide
private theorem masksAll : ∀ t,masks t := by
  refine from_blocks (k:=66) masks (by decide) ?_
  intro i; fin_cases i
  · exact masksB0
  · exact masksB1
  · exact masksB2
  · exact masksB3
  · exact masksB4
  · exact masksB5
  · exact masksB6
  · exact masksB7
  · exact masksB8
  · exact masksB9
  · exact masksB10
  · exact masksB11
  · exact masksB12
  · exact masksB13
  · exact masksB14
  · exact masksB15
  · exact masksB16
  · exact masksB17
  · exact masksB18
  · exact masksB19
  · exact masksB20
  · exact masksB21
  · exact masksB22
  · exact masksB23
  · exact masksB24
  · exact masksB25
  · exact masksB26
  · exact masksB27
  · exact masksB28
  · exact masksB29
  · exact masksB30
  · exact masksB31
  · exact masksB32
  · exact masksB33
  · exact masksB34
  · exact masksB35
  · exact masksB36
  · exact masksB37
  · exact masksB38
  · exact masksB39
  · exact masksB40
  · exact masksB41
  · exact masksB42
  · exact masksB43
  · exact masksB44
  · exact masksB45
  · exact masksB46
  · exact masksB47
  · exact masksB48
  · exact masksB49
  · exact masksB50
  · exact masksB51
  · exact masksB52
  · exact masksB53
  · exact masksB54
  · exact masksB55
  · exact masksB56
  · exact masksB57
  · exact masksB58
  · exact masksB59
  · exact masksB60
  · exact masksB61
  · exact masksB62
  · exact masksB63
  · exact masksB64
  · exact masksB65

private abbrev coordinates (t : Fin 264) := ∀ j i,bank.point t j i=cornerNum atlas t j i
private theorem coordinatesB0 : block coordinates 0 := by decide
private theorem coordinatesB1 : block coordinates 1 := by decide
private theorem coordinatesB2 : block coordinates 2 := by decide
private theorem coordinatesB3 : block coordinates 3 := by decide
private theorem coordinatesB4 : block coordinates 4 := by decide
private theorem coordinatesB5 : block coordinates 5 := by decide
private theorem coordinatesB6 : block coordinates 6 := by decide
private theorem coordinatesB7 : block coordinates 7 := by decide
private theorem coordinatesB8 : block coordinates 8 := by decide
private theorem coordinatesB9 : block coordinates 9 := by decide
private theorem coordinatesB10 : block coordinates 10 := by decide
private theorem coordinatesB11 : block coordinates 11 := by decide
private theorem coordinatesB12 : block coordinates 12 := by decide
private theorem coordinatesB13 : block coordinates 13 := by decide
private theorem coordinatesB14 : block coordinates 14 := by decide
private theorem coordinatesB15 : block coordinates 15 := by decide
private theorem coordinatesB16 : block coordinates 16 := by decide
private theorem coordinatesB17 : block coordinates 17 := by decide
private theorem coordinatesB18 : block coordinates 18 := by decide
private theorem coordinatesB19 : block coordinates 19 := by decide
private theorem coordinatesB20 : block coordinates 20 := by decide
private theorem coordinatesB21 : block coordinates 21 := by decide
private theorem coordinatesB22 : block coordinates 22 := by decide
private theorem coordinatesB23 : block coordinates 23 := by decide
private theorem coordinatesB24 : block coordinates 24 := by decide
private theorem coordinatesB25 : block coordinates 25 := by decide
private theorem coordinatesB26 : block coordinates 26 := by decide
private theorem coordinatesB27 : block coordinates 27 := by decide
private theorem coordinatesB28 : block coordinates 28 := by decide
private theorem coordinatesB29 : block coordinates 29 := by decide
private theorem coordinatesB30 : block coordinates 30 := by decide
private theorem coordinatesB31 : block coordinates 31 := by decide
private theorem coordinatesB32 : block coordinates 32 := by decide
private theorem coordinatesB33 : block coordinates 33 := by decide
private theorem coordinatesB34 : block coordinates 34 := by decide
private theorem coordinatesB35 : block coordinates 35 := by decide
private theorem coordinatesB36 : block coordinates 36 := by decide
private theorem coordinatesB37 : block coordinates 37 := by decide
private theorem coordinatesB38 : block coordinates 38 := by decide
private theorem coordinatesB39 : block coordinates 39 := by decide
private theorem coordinatesB40 : block coordinates 40 := by decide
private theorem coordinatesB41 : block coordinates 41 := by decide
private theorem coordinatesB42 : block coordinates 42 := by decide
private theorem coordinatesB43 : block coordinates 43 := by decide
private theorem coordinatesB44 : block coordinates 44 := by decide
private theorem coordinatesB45 : block coordinates 45 := by decide
private theorem coordinatesB46 : block coordinates 46 := by decide
private theorem coordinatesB47 : block coordinates 47 := by decide
private theorem coordinatesB48 : block coordinates 48 := by decide
private theorem coordinatesB49 : block coordinates 49 := by decide
private theorem coordinatesB50 : block coordinates 50 := by decide
private theorem coordinatesB51 : block coordinates 51 := by decide
private theorem coordinatesB52 : block coordinates 52 := by decide
private theorem coordinatesB53 : block coordinates 53 := by decide
private theorem coordinatesB54 : block coordinates 54 := by decide
private theorem coordinatesB55 : block coordinates 55 := by decide
private theorem coordinatesB56 : block coordinates 56 := by decide
private theorem coordinatesB57 : block coordinates 57 := by decide
private theorem coordinatesB58 : block coordinates 58 := by decide
private theorem coordinatesB59 : block coordinates 59 := by decide
private theorem coordinatesB60 : block coordinates 60 := by decide
private theorem coordinatesB61 : block coordinates 61 := by decide
private theorem coordinatesB62 : block coordinates 62 := by decide
private theorem coordinatesB63 : block coordinates 63 := by decide
private theorem coordinatesB64 : block coordinates 64 := by decide
private theorem coordinatesB65 : block coordinates 65 := by decide
private theorem coordinatesAll : ∀ t,coordinates t := by
  refine from_blocks (k:=66) coordinates (by decide) ?_
  intro i; fin_cases i
  · exact coordinatesB0
  · exact coordinatesB1
  · exact coordinatesB2
  · exact coordinatesB3
  · exact coordinatesB4
  · exact coordinatesB5
  · exact coordinatesB6
  · exact coordinatesB7
  · exact coordinatesB8
  · exact coordinatesB9
  · exact coordinatesB10
  · exact coordinatesB11
  · exact coordinatesB12
  · exact coordinatesB13
  · exact coordinatesB14
  · exact coordinatesB15
  · exact coordinatesB16
  · exact coordinatesB17
  · exact coordinatesB18
  · exact coordinatesB19
  · exact coordinatesB20
  · exact coordinatesB21
  · exact coordinatesB22
  · exact coordinatesB23
  · exact coordinatesB24
  · exact coordinatesB25
  · exact coordinatesB26
  · exact coordinatesB27
  · exact coordinatesB28
  · exact coordinatesB29
  · exact coordinatesB30
  · exact coordinatesB31
  · exact coordinatesB32
  · exact coordinatesB33
  · exact coordinatesB34
  · exact coordinatesB35
  · exact coordinatesB36
  · exact coordinatesB37
  · exact coordinatesB38
  · exact coordinatesB39
  · exact coordinatesB40
  · exact coordinatesB41
  · exact coordinatesB42
  · exact coordinatesB43
  · exact coordinatesB44
  · exact coordinatesB45
  · exact coordinatesB46
  · exact coordinatesB47
  · exact coordinatesB48
  · exact coordinatesB49
  · exact coordinatesB50
  · exact coordinatesB51
  · exact coordinatesB52
  · exact coordinatesB53
  · exact coordinatesB54
  · exact coordinatesB55
  · exact coordinatesB56
  · exact coordinatesB57
  · exact coordinatesB58
  · exact coordinatesB59
  · exact coordinatesB60
  · exact coordinatesB61
  · exact coordinatesB62
  · exact coordinatesB63
  · exact coordinatesB64
  · exact coordinatesB65

theorem separated : Separated true atlas bank where
  points := coordinatesAll
  proper := by decide
  width := by decide
  sides := signsAll
  cover := masksAll

theorem interiors {t u : Fin 264} (ne : t≠u) :
    Disjoint (interior (Panels.cone (developedRay checked t)))
      (interior (Panels.cone (developedRay checked u))) := interior_disjoint checked separated ne

end
end SquareHex.MixedMoves.MixedFan73T00Sep
#print axioms SquareHex.MixedMoves.MixedFan73T00Sep.interiors
