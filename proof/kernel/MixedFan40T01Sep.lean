import MixedFan40T01
import MixedTemplateSeparation
import MixedCertificateBlocks

namespace SquareHex.MixedMoves.MixedFan40T01Sep
open Template MixedFan40T01
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

private def w0 : Col := ![(0,0),(1,0),(-1,0),(0,0)]
private def w1 : Col := ![(0,0),(0,0),(1,0),(-1,0)]
private def w2 : Col := ![(0,0),(0,0),(0,0),(1,0)]
private def w3 : Col := ![(0,0),(1,0),(0,0),(-1,0)]
private def w4 : Col := ![(0,0),(0,0),(1,0),(0,0)]
private def w5 : Col := ![(0,0),(0,0),(6,0),(3,1)]
private def w6 : Col := ![(0,0),(1,0),(0,0),(0,0)]
private def w7 : Col := ![(0,0),(6,0),(0,0),(3,1)]
private def w8 : Col := ![(0,0),(0,0),(2,0),(-3,1)]
private def w9 : Col := ![(0,0),(2,0),(0,0),(-3,1)]
private def w10 : Col := ![(0,0),(2,0),(4,0),(3,1)]
private def w11 : Col := ![(0,0),(6,0),(0,0),(-21,5)]
private def w12 : Col := ![(0,0),(6,0),(3,1),(0,0)]
private def w13 : Col := ![(0,0),(4,0),(3,1),(2,0)]
private def w14 : Col := ![(0,0),(0,0),(14,0),(21,5)]
private def w15 : Col := ![(0,0),(6,0),(-12,0),(-3,-1)]
private def w16 : Col := ![(0,0),(0,0),(30,0),(9,1)]
private def w17 : Col := ![(0,0),(2,0),(-3,1),(0,0)]
private def w18 : Col := ![(0,0),(10,0),(0,0),(1,-1)]
private def w19 : Col := ![(0,0),(12,0),(3,1),(-6,0)]
private def w20 : Col := ![(0,0),(0,0),(2,0),(-1,-1)]
private def w21 : Col := ![(0,0),(6,0),(3,3),(6,2)]
private def w22 : Col := ![(0,0),(4,0),(1,1),(3,1)]
private def w23 : Col := ![(0,0),(0,0),(6,0),(-7,1)]
private def w24 : Col := ![(0,0),(6,0),(-3,1),(-6,2)]
private def w25 : Col := ![(0,0),(14,0),(21,5),(0,0)]
private def w26 : Col := ![(0,0),(2,0),(3,-1),(-6,2)]
private def w27 : Col := ![(0,0),(2,0),(0,0),(9,-1)]
private def w28 : Col := ![(0,0),(6,0),(-6,2),(9,-1)]
private def w29 : Col := ![(0,0),(14,0),(0,0),(-21,-3)]
private def w30 : Col := ![(0,0),(30,0),(9,1),(0,0)]
private def w31 : Col := ![(0,0),(2,0),(-1,-1),(0,0)]
private def w32 : Col := ![(0,0),(6,0),(-9,3),(24,-4)]
private def w33 : Col := ![(0,0),(4,0),(-3,1),(9,-1)]
private def w34 : Col := ![(0,0),(6,0),(-2,2),(3,1)]
private def w35 : Col := ![(0,0),(30,0),(18,2),(-3,3)]
private def w36 : Col := ![(0,0),(10,0),(9,1),(-2,2)]
private def w37 : Col := ![(0,0),(6,0),(-7,1),(0,0)]
private def w38 : Col := ![(0,0),(20,0),(12,2),(3,3)]
private def v0 : Col := ![(20,0),(0,0),(0,0),(0,0)]
private def v1 : Col := ![(20,0),(20,0),(0,0),(0,0)]
private def v2 : Col := ![(0,0),(20,0),(20,0),(0,0)]
private def v3 : Col := ![(-20,0),(20,0),(20,0),(20,0)]
private def v4 : Col := ![(20,0),(0,0),(20,0),(0,0)]
private def v5 : Col := ![(0,0),(20,0),(0,0),(20,0)]
private def v6 : Col := ![(24,4),(26,6),(26,6),(-24,-4)]
private def v7 : Col := ![(0,0),(0,0),(20,0),(20,0)]
private def v8 : Col := ![(20,0),(0,0),(0,0),(20,0)]
private def v9 : Col := ![(24,4),(26,6),(-24,-4),(26,6)]
private def v10 : Col := ![(22,2),(13,3),(3,3),(-12,-2)]
private def v11 : Col := ![(24,4),(-24,-4),(26,6),(26,6)]
private def v12 : Col := ![(42,2),(-7,3),(23,3),(-12,-2)]
private def v13 : Col := ![(42,2),(23,3),(-12,-2),(-7,3)]
private def v14 : Col := ![(62,2),(-7,3),(3,3),(-12,-2)]
private def v15 : Col := ![(52,12),(38,8),(13,3),(-27,-7)]
private def v16 : Col := ![(22,2),(-12,-2),(13,3),(3,3)]
private def v17 : Col := ![(50,10),(-10,0),(35,5),(-5,-5)]
private def v18 : Col := ![(22,2),(3,3),(-12,-2),(13,3)]
private def v19 : Col := ![(62,2),(3,3),(-12,-2),(-7,3)]
private def v20 : Col := ![(50,10),(35,5),(-5,-5),(-10,0)]
private def v21 : Col := ![(28,8),(32,2),(7,-3),(-3,-3)]
private def v22 : Col := ![(42,2),(-12,-2),(-7,3),(23,3)]
private def v23 : Col := ![(62,2),(-12,-2),(-7,3),(3,3)]
private def v24 : Col := ![(52,12),(-27,-7),(38,8),(13,3)]
private def v25 : Col := ![(28,8),(-3,-3),(32,2),(7,-3)]
private def v26 : Col := ![(52,12),(13,3),(-27,-7),(38,8)]
private def v27 : Col := ![(70,10),(5,5),(10,0),(-15,-5)]
private def v28 : Col := ![(48,8),(12,2),(7,-3),(-3,-3)]
private def v29 : Col := ![(50,10),(-5,-5),(-10,0),(35,5)]
private def v30 : Col := ![(70,10),(-10,0),(15,5),(-5,-5)]
private def v31 : Col := ![(48,8),(-3,-3),(12,2),(7,-3)]
private def v32 : Col := ![(28,8),(7,-3),(-3,-3),(32,2)]
private def v33 : Col := ![(70,10),(15,5),(-5,-5),(-10,0)]
private def v34 : Col := ![(120,20),(5,5),(10,0),(-35,-5)]
private def v35 : Col := ![(70,10),(-15,-5),(5,5),(10,0)]
private def v36 : Col := ![(178,38),(-13,-3),(27,7),(-38,-8)]
private def v37 : Col := ![(70,10),(10,0),(-15,-5),(5,5)]
private def v38 : Col := ![(48,8),(7,-3),(-3,-3),(12,2)]
private def v39 : Col := ![(178,38),(27,7),(-38,-8),(-13,-3)]
private def v40 : Col := ![(112,12),(-7,3),(3,3),(-32,-2)]
private def v41 : Col := ![(70,10),(-5,-5),(-10,0),(15,5)]
private def v42 : Col := ![(120,20),(-35,-5),(5,5),(10,0)]
private def v43 : Col := ![(120,20),(10,0),(-35,-5),(5,5)]
private def v44 : Col := ![(112,12),(3,3),(-32,-2),(-7,3)]
private def v45 : Col := ![(98,18),(12,2),(7,-3),(-23,-3)]
private def v46 : Col := ![(90,10),(0,0),(0,0),(-20,0)]
private def v47 : Col := ![(178,38),(-38,-8),(-13,-3),(27,7)]
private def v48 : Col := ![(112,12),(-32,-2),(-7,3),(3,3)]
private def v49 : Col := ![(78,18),(-3,-3),(12,2),(-13,-3)]
private def v50 : Col := ![(78,18),(12,2),(-13,-3),(-3,-3)]
private def v51 : Col := ![(90,10),(0,0),(-20,0),(0,0)]
private def v52 : Col := ![(206,46),(24,4),(-26,-6),(-26,-6)]
private def v53 : Col := ![(98,18),(-23,-3),(12,2),(7,-3)]
private def v54 : Col := ![(90,10),(-20,0),(0,0),(0,0)]
private def v55 : Col := ![(206,46),(-26,-6),(24,4),(-26,-6)]
private def v56 : Col := ![(98,18),(7,-3),(-23,-3),(12,2)]
private def v57 : Col := ![(78,18),(-13,-3),(-3,-3),(12,2)]
private def v58 : Col := ![(206,46),(-26,-6),(-26,-6),(24,4)]
private def v59 : Col := ![(140,20),(0,0),(-20,0),(-20,0)]
private def v60 : Col := ![(140,20),(-20,0),(0,0),(-20,0)]
private def v61 : Col := ![(190,30),(-20,0),(-20,0),(-20,0)]
private def v62 : Col := ![(140,20),(-20,0),(-20,0),(0,0)]
private def wallRow (t : Fin 39) : Col := (if t.val<19 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then w0 else w1) else (if t.val<3 then w2 else w3)) else (if t.val<6 then (if t.val<5 then w4 else w5) else (if t.val<7 then w6 else (if t.val<8 then w7 else w8)))) else (if t.val<14 then (if t.val<11 then (if t.val<10 then w9 else w10) else (if t.val<12 then w11 else (if t.val<13 then w12 else w13))) else (if t.val<16 then (if t.val<15 then w14 else w15) else (if t.val<17 then w16 else (if t.val<18 then w17 else w18))))) else (if t.val<29 then (if t.val<24 then (if t.val<21 then (if t.val<20 then w19 else w20) else (if t.val<22 then w21 else (if t.val<23 then w22 else w23))) else (if t.val<26 then (if t.val<25 then w24 else w25) else (if t.val<27 then w26 else (if t.val<28 then w27 else w28)))) else (if t.val<34 then (if t.val<31 then (if t.val<30 then w29 else w30) else (if t.val<32 then w31 else (if t.val<33 then w32 else w33))) else (if t.val<36 then (if t.val<35 then w34 else w35) else (if t.val<37 then w36 else (if t.val<38 then w37 else w38))))))
private def cornersOf (t : Fin 120) : I4 → Col := (if t.val<60 then (if t.val<30 then (if t.val<15 then (if t.val<7 then (if t.val<3 then (if t.val<1 then ![v0,v1,v2,v3] else (if t.val<2 then ![v0,v4,v2,v3] else ![v0,v1,v5,v3])) else (if t.val<5 then (if t.val<4 then ![v0,v1,v2,v6] else ![v0,v4,v7,v3]) else (if t.val<6 then ![v0,v4,v2,v6] else ![v0,v8,v5,v3]))) else (if t.val<11 then (if t.val<9 then (if t.val<8 then ![v0,v1,v5,v9] else ![v0,v1,v10,v6]) else (if t.val<10 then ![v0,v8,v7,v3] else ![v0,v4,v7,v11])) else (if t.val<13 then (if t.val<12 then ![v0,v4,v12,v6] else ![v0,v8,v5,v9]) else (if t.val<14 then ![v0,v1,v13,v9] else ![v0,v14,v10,v6])))) else (if t.val<22 then (if t.val<18 then (if t.val<16 then ![v0,v1,v10,v15] else (if t.val<17 then ![v0,v8,v7,v11] else ![v0,v4,v16,v11])) else (if t.val<20 then (if t.val<19 then ![v0,v14,v12,v6] else ![v0,v4,v12,v17]) else (if t.val<21 then ![v0,v8,v18,v9] else ![v0,v19,v13,v9]))) else (if t.val<26 then (if t.val<24 then (if t.val<23 then ![v0,v1,v13,v20] else ![v0,v14,v10,v15]) else (if t.val<25 then ![v0,v1,v21,v15] else ![v0,v8,v22,v11])) else (if t.val<28 then (if t.val<27 then ![v0,v23,v16,v11] else ![v0,v4,v16,v24]) else (if t.val<29 then ![v0,v14,v12,v17] else ![v0,v4,v25,v17]))))) else (if t.val<45 then (if t.val<37 then (if t.val<33 then (if t.val<31 then ![v0,v19,v18,v9] else (if t.val<32 then ![v0,v8,v18,v26] else ![v0,v19,v13,v20])) else (if t.val<35 then (if t.val<34 then ![v0,v1,v21,v20] else ![v0,v14,v27,v15]) else (if t.val<36 then ![v0,v28,v21,v15] else ![v0,v23,v22,v11]))) else (if t.val<41 then (if t.val<39 then (if t.val<38 then ![v0,v8,v22,v29] else ![v0,v23,v16,v24]) else (if t.val<40 then ![v0,v4,v25,v24] else ![v0,v14,v30,v17])) else (if t.val<43 then (if t.val<42 then ![v0,v31,v25,v17] else ![v0,v19,v18,v26]) else (if t.val<44 then ![v0,v8,v32,v26] else ![v0,v19,v33,v20])))) else (if t.val<52 then (if t.val<48 then (if t.val<46 then ![v0,v28,v21,v20] else (if t.val<47 then ![v0,v28,v27,v15] else ![v0,v14,v27,v34])) else (if t.val<50 then (if t.val<49 then ![v0,v23,v22,v29] else ![v0,v8,v32,v29]) else (if t.val<51 then ![v0,v23,v35,v24] else ![v0,v31,v25,v24]))) else (if t.val<56 then (if t.val<54 then (if t.val<53 then ![v0,v31,v30,v17] else ![v0,v14,v30,v36]) else (if t.val<55 then ![v0,v19,v37,v26] else ![v0,v38,v32,v26])) else (if t.val<58 then (if t.val<57 then ![v0,v28,v33,v20] else ![v0,v19,v33,v39]) else (if t.val<59 then ![v0,v28,v27,v34] else ![v0,v14,v40,v34])))))) else (if t.val<90 then (if t.val<75 then (if t.val<67 then (if t.val<63 then (if t.val<61 then ![v0,v23,v41,v29] else (if t.val<62 then ![v0,v38,v32,v29] else ![v0,v31,v35,v24])) else (if t.val<65 then (if t.val<64 then ![v0,v23,v35,v42] else ![v0,v31,v30,v36]) else (if t.val<66 then ![v0,v14,v40,v36] else ![v0,v38,v37,v26]))) else (if t.val<71 then (if t.val<69 then (if t.val<68 then ![v0,v19,v37,v43] else ![v0,v28,v33,v39]) else (if t.val<70 then ![v0,v19,v44,v39] else ![v0,v28,v45,v34])) else (if t.val<73 then (if t.val<72 then ![v0,v46,v40,v34] else ![v0,v38,v41,v29]) else (if t.val<74 then ![v0,v23,v41,v47] else ![v0,v31,v35,v42])))) else (if t.val<82 then (if t.val<78 then (if t.val<76 then ![v0,v23,v48,v42] else (if t.val<77 then ![v0,v31,v49,v36] else ![v0,v46,v40,v36])) else (if t.val<80 then (if t.val<79 then ![v0,v38,v37,v43] else ![v0,v19,v44,v43]) else (if t.val<81 then ![v0,v28,v50,v39] else ![v0,v51,v44,v39]))) else (if t.val<86 then (if t.val<84 then (if t.val<83 then ![v0,v46,v45,v34] else ![v0,v28,v45,v52]) else (if t.val<85 then ![v0,v38,v41,v47] else ![v0,v23,v48,v47])) else (if t.val<88 then (if t.val<87 then ![v0,v31,v53,v42] else ![v0,v54,v48,v42]) else (if t.val<89 then ![v0,v46,v49,v36] else ![v0,v31,v49,v55]))))) else (if t.val<105 then (if t.val<97 then (if t.val<93 then (if t.val<91 then ![v0,v38,v56,v43] else (if t.val<92 then ![v0,v51,v44,v43] else ![v0,v51,v50,v39])) else (if t.val<95 then (if t.val<94 then ![v0,v28,v50,v52] else ![v0,v46,v45,v52]) else (if t.val<96 then ![v0,v38,v57,v47] else ![v0,v54,v48,v47]))) else (if t.val<101 then (if t.val<99 then (if t.val<98 then ![v0,v54,v53,v42] else ![v0,v31,v53,v55]) else (if t.val<100 then ![v0,v46,v49,v55] else ![v0,v51,v56,v43])) else (if t.val<103 then (if t.val<102 then ![v0,v38,v56,v58] else ![v0,v51,v50,v52]) else (if t.val<104 then ![v0,v46,v59,v52] else ![v0,v54,v57,v47])))) else (if t.val<112 then (if t.val<108 then (if t.val<106 then ![v0,v38,v57,v58] else (if t.val<107 then ![v0,v54,v53,v55] else ![v0,v46,v60,v55])) else (if t.val<110 then (if t.val<109 then ![v0,v51,v56,v58] else ![v0,v51,v59,v52]) else (if t.val<111 then ![v0,v46,v59,v61] else ![v0,v54,v57,v58]))) else (if t.val<116 then (if t.val<114 then (if t.val<113 then ![v0,v54,v60,v55] else ![v0,v46,v60,v61]) else (if t.val<115 then ![v0,v51,v62,v58] else ![v0,v51,v59,v61])) else (if t.val<118 then (if t.val<117 then ![v0,v54,v62,v58] else ![v0,v54,v60,v61]) else (if t.val<119 then ![v0,v51,v62,v61] else ![v0,v54,v62,v61])))))))
private def plus (t : Fin 120) : ℕ := (if t.val<60 then (if t.val<30 then (if t.val<15 then (if t.val<7 then (if t.val<3 then (if t.val<1 then 7 else (if t.val<2 then 14 else 29)) else (if t.val<5 then (if t.val<4 then 35 else 70) else (if t.val<6 then 186 else 21))) else (if t.val<11 then (if t.val<9 then (if t.val<8 then 269 else 451) else (if t.val<10 then 84 else 646)) else (if t.val<13 then (if t.val<12 then 3130 else 4485) else (if t.val<14 then 25613 else 35162)))) else (if t.val<22 then (if t.val<18 then (if t.val<16 then 73923 else (if t.val<17 then 131220 else 131206)) else (if t.val<20 then (if t.val<19 then 2330 else 263226) else (if t.val<21 then 131461 else 672781))) else (if t.val<26 then (if t.val<24 then (if t.val<23 then 8393 else 2232410) else (if t.val<25 then 12591299 else 50332308)) else (if t.val<28 then (if t.val<27 then 33554580 else 134356998) else (if t.val<29 then 268828954 else 805446706))))) else (if t.val<45 then (if t.val<37 then (if t.val<33 then (if t.val<31 then 150661 else (if t.val<32 then 1092616581 else 4325577)) else (if t.val<35 then (if t.val<34 then 5251273 else 4345434202) else (if t.val<36 then 8396995 else 100663444))) else (if t.val<41 then (if t.val<39 then (if t.val<38 then 18875300 else 8589942804) else (if t.val<40 then 268575794 else 17180262682)) else (if t.val<43 then (if t.val<42 then 537011250 else 51539889285) else (if t.val<44 then 206177304965 else 274878038217)))) else (if t.val<52 then (if t.val<48 then (if t.val<46 then 1056969 else (if t.val<47 then 6492913731 else 50466906)) else (if t.val<50 then (if t.val<49 then 73016541604 else 70885835172) else (if t.val<51 then 274877915156 else 140338))) else (if t.val<56 then (if t.val<54 then (if t.val<53 then 17180008498 else 393498) else (if t.val<55 then 17180150917 else 137457828229)) else (if t.val<58 then (if t.val<57 then 283469021385 else 131273) else (if t.val<59 then 70917423171 else 207265861722)))))) else (if t.val<90 then (if t.val<75 then (if t.val<67 then (if t.val<63 then (if t.val<61 then 4297064868 else (if t.val<62 then 2166358436 else 274883159090)) else (if t.val<65 then (if t.val<64 then 8212 else 34359877906) else (if t.val<66 then 69793353754 else 17448307845))) else (if t.val<71 then (if t.val<69 then (if t.val<68 then 281733 else 8591114441) else (if t.val<70 then 939524297 else 2197946435)) else (if t.val<73 then (if t.val<72 then 138546384986 else 6444548516) else (if t.val<74 then 2097572 else 5252146)))) else (if t.val<82 then (if t.val<78 then (if t.val<76 then 12582932 else (if t.val<77 then 139538 else 1073877018)) else (if t.val<80 then (if t.val<79 then 268438661 else 268699781) else (if t.val<81 then 1179849 else 671088841))) else (if t.val<86 then (if t.val<84 then (if t.val<83 then 2181169219 else 16908355) else (if t.val<85 then 2149581220 else 4260132)) else (if t.val<88 then (if t.val<87 then 1073202 else 8388628) else (if t.val<89 then 135194 else 532754))))) else (if t.val<105 then (if t.val<97 then (if t.val<93 then (if t.val<91 then 3205 else (if t.val<92 then 264325 else 201)) else (if t.val<95 then (if t.val<94 then 84017737 else 131139) else (if t.val<96 then 420 else 65828))) else (if t.val<101 then (if t.val<99 then (if t.val<98 then 1065010 else 8466) else (if t.val<100 then 4122 else 2181)) else (if t.val<103 then (if t.val<102 then 33925 else 585) else (if t.val<104 then 67 else 292)))) else (if t.val<112 then (if t.val<108 then (if t.val<106 then 1188 else (if t.val<107 then 274 else 26)) else (if t.val<110 then (if t.val<109 then 133 else 73) else (if t.val<111 then 3 else 36))) else (if t.val<116 then (if t.val<114 then (if t.val<113 then 18 else 10) else (if t.val<115 then 5 else 9)) else (if t.val<118 then (if t.val<117 then 4 else 2) else (if t.val<119 then 1 else 0)))))))
private def minus (t : Fin 120) : ℕ := (if t.val<60 then (if t.val<30 then (if t.val<15 then (if t.val<7 then (if t.val<3 then (if t.val<1 then 0 else (if t.val<2 then 1 else 2)) else (if t.val<5 then (if t.val<4 then 4 else 9) else (if t.val<6 then 5 else 10))) else (if t.val<11 then (if t.val<9 then (if t.val<8 then 18 else 36) else (if t.val<10 then 3 else 73)) else (if t.val<13 then (if t.val<12 then 133 else 26) else (if t.val<14 then 274 else 164)))) else (if t.val<22 then (if t.val<18 then (if t.val<16 then 292 else (if t.val<17 then 67 else 585)) else (if t.val<20 then (if t.val<19 then 33925 else 2181) else (if t.val<21 then 4122 else 8466))) else (if t.val<26 then (if t.val<24 then (if t.val<23 then 1065234 else 420) else (if t.val<25 then 65828 else 131139)) else (if t.val<28 then (if t.val<27 then 67240521 else 201) else (if t.val<29 then 3205 else 264325))))) else (if t.val<45 then (if t.val<37 then (if t.val<33 then (if t.val<31 then 532754 else (if t.val<32 then 135194 else 1073426)) else (if t.val<35 then (if t.val<34 then 8454436 else 2149581220) else (if t.val<36 then 4260132 else 16908355))) else (if t.val<41 then (if t.val<39 then (if t.val<38 then 2181169219 else 1179849) else (if t.val<40 then 671088841 else 268438661)) else (if t.val<43 then (if t.val<42 then 268699781 else 139538) else (if t.val<44 then 1073877018 else 5267730)))) else (if t.val<52 then (if t.val<48 then (if t.val<46 then 12648740 else (if t.val<47 then 2097572 else 6444548516)) else (if t.val<50 then (if t.val<49 then 2197946435 else 138512830490) else (if t.val<51 then 8591114441 else 939524297))) else (if t.val<56 then (if t.val<54 then (if t.val<53 then 281733 else 17448307845) else (if t.val<55 then 34359877906 else 69793353754)) else (if t.val<58 then (if t.val<57 then 8484 else 274883174674) else (if t.val<59 then 4297064868 else 2166358436)))))) else (if t.val<90 then (if t.val<75 then (if t.val<67 then (if t.val<63 then (if t.val<61 then 70917423171 else (if t.val<62 then 207232307226 else 131273)) else (if t.val<65 then (if t.val<64 then 283469021385 else 17180150917) else (if t.val<66 then 137457828133 else 393498))) else (if t.val<71 then (if t.val<69 then (if t.val<68 then 17180008722 else 274877915428) else (if t.val<70 then 155922 else 73016541604)) else (if t.val<73 then (if t.val<72 then 70885835172 else 16912410) else (if t.val<74 then 6492913731 else 274878038217)))) else (if t.val<82 then (if t.val<78 then (if t.val<76 then 1056969 else (if t.val<77 then 51539872901 else 206177304869)) else (if t.val<80 then (if t.val<79 then 17180262682 else 537011474) else (if t.val<81 then 8589943076 else 268576018))) else (if t.val<86 then (if t.val<84 then (if t.val<83 then 18874788 else 102760868) else (if t.val<85 then 4311879706 else 8396995)) else (if t.val<88 then (if t.val<87 then 4325577 else 5251273) else (if t.val<89 then 1092616485 else 150661))))) else (if t.val<105 then (if t.val<97 then (if t.val<93 then (if t.val<91 then 268828954 else (if t.val<92 then 805446930 else 134356998)) else (if t.val<95 then (if t.val<94 then 35652004 else 52429220) else (if t.val<96 then 2232346 else 12591299))) else (if t.val<101 then (if t.val<99 then (if t.val<98 then 8393 else 672781) else (if t.val<100 then 131365 else 263450)) else (if t.val<103 then (if t.val<102 then 2330 else 131206) else (if t.val<104 then 131492 else 65683)))) else (if t.val<112 then (if t.val<108 then (if t.val<106 then 35098 else (if t.val<107 then 24589 else 4389)) else (if t.val<110 then (if t.val<109 then 3354 else 646) else (if t.val<111 then 100 else 403))) else (if t.val<116 then (if t.val<114 then (if t.val<113 then 301 else 21) else (if t.val<115 then 154 else 70)) else (if t.val<118 then (if t.val<117 then 51 else 29) else (if t.val<119 then 14 else 7)))))))
def bank : Bank (Fin 120) 39 := ⟨wallRow,cornersOf,plus,minus⟩

private abbrev signs (t : Fin 120) := ∀ w : Fin 39, ((bank.plus t).testBit w.val → ∀ j,nonnegative false (zdot false (bank.row w) (bank.point t j))) ∧ ((bank.minus t).testBit w.val → ∀ j,nonnegative false (zscale (-1) (zdot false (bank.row w) (bank.point t j))))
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
private theorem signsAll : ∀ t,signs t := by
  refine from_blocks (k:=30) signs (by decide) ?_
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

private abbrev masks (t : Fin 120) := ∀ u : Fin 120, t≠u → bank.overlap t u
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
private theorem masksAll : ∀ t,masks t := by
  refine from_blocks (k:=30) masks (by decide) ?_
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

private abbrev coordinates (t : Fin 120) := ∀ j i,bank.point t j i=cornerNum atlas t j i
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
private theorem coordinatesAll : ∀ t,coordinates t := by
  refine from_blocks (k:=30) coordinates (by decide) ?_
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

theorem separated : Separated false atlas bank where
  points := coordinatesAll
  proper := by decide
  width := by decide
  sides := signsAll
  cover := masksAll

theorem interiors {t u : Fin 120} (ne : t≠u) :
    Disjoint (interior (Panels.cone (developedRay checked t)))
      (interior (Panels.cone (developedRay checked u))) := interior_disjoint checked separated ne

end
end SquareHex.MixedMoves.MixedFan40T01Sep
#print axioms SquareHex.MixedMoves.MixedFan40T01Sep.interiors
