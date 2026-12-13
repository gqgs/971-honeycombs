import MixedEdge73M0S07P00
import MixedEdge73M0S07P01
import MixedEdge73M0S07P02
import MixedFan73T01Sep
import MixedFan73T02Sep
import MixedFan73T03Sep
import MixedFan73T04Sep
namespace SquareHex.MixedMoves.MixedEdge73M0S07
open Template VertexCompletions EdgeCompletions
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
private def p0 (t : Fin 20) : Fin 88 × Bool := (if t.val<10 then (if t.val<5 then (if t.val<2 then (if t.val<1 then (0,false) else (0,true)) else (if t.val<3 then (2,false) else (if t.val<4 then (1,false) else (2,true)))) else (if t.val<7 then (if t.val<6 then (1,true) else (3,false)) else (if t.val<8 then (4,false) else (if t.val<9 then (3,true) else (4,true))))) else (if t.val<15 then (if t.val<12 then (if t.val<11 then (6,false) else (5,false)) else (if t.val<13 then (6,true) else (if t.val<14 then (5,true) else (7,false)))) else (if t.val<17 then (if t.val<16 then (8,false) else (7,true)) else (if t.val<18 then (8,true) else (if t.val<19 then (9,false) else (9,true))))))
private theorem law0 : projection MixedFan73T01.atlas (doubled MixedVertex73M0S07.base) p0 := by
  unfold projection; decide
private def pkt0 (a : Fin 20) : Packet true (doubled MixedVertex73M0S07.base) (p0 a) 1 where
  size := 20
  width := _
  atlas := MixedFan73T01.atlas
  bank := MixedFan73T01Sep.bank
  checked := MixedFan73T01.checked
  separated := MixedFan73T01Sep.separated
  image := p0
  preserves := law0
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p1 (t : Fin 24) : Fin 88 × Bool := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then (10,false) else (if t.val<2 then (10,true) else (12,false))) else (if t.val<4 then (11,false) else (if t.val<5 then (12,true) else (11,true)))) else (if t.val<9 then (if t.val<7 then (13,false) else (if t.val<8 then (14,false) else (13,true))) else (if t.val<10 then (14,true) else (if t.val<11 then (16,false) else (15,false))))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then (16,true) else (if t.val<14 then (15,true) else (17,false))) else (if t.val<16 then (18,false) else (if t.val<17 then (17,true) else (18,true)))) else (if t.val<21 then (if t.val<19 then (20,false) else (if t.val<20 then (19,false) else (20,true))) else (if t.val<22 then (19,true) else (if t.val<23 then (21,false) else (21,true))))))
private theorem law1 : projection MixedFan73T04.atlas (doubled MixedVertex73M0S07.base) p1 := by
  unfold projection; decide
private def pkt1 (a : Fin 24) : Packet true (doubled MixedVertex73M0S07.base) (p1 a) 1 where
  size := 24
  width := _
  atlas := MixedFan73T04.atlas
  bank := MixedFan73T04Sep.bank
  checked := MixedFan73T04.checked
  separated := MixedFan73T04Sep.separated
  image := p1
  preserves := law1
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p2 (t : Fin 24) : Fin 88 × Bool := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then (32,false) else (if t.val<2 then (32,true) else (29,false))) else (if t.val<4 then (33,false) else (if t.val<5 then (29,true) else (33,true)))) else (if t.val<9 then (if t.val<7 then (28,false) else (if t.val<8 then (31,false) else (28,true))) else (if t.val<10 then (31,true) else (if t.val<11 then (25,false) else (30,false))))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then (25,true) else (if t.val<14 then (30,true) else (24,false))) else (if t.val<16 then (27,false) else (if t.val<17 then (24,true) else (27,true)))) else (if t.val<21 then (if t.val<19 then (22,false) else (if t.val<20 then (26,false) else (22,true))) else (if t.val<22 then (26,true) else (if t.val<23 then (23,false) else (23,true))))))
private theorem law2 : projection MixedFan73T02.atlas (doubled MixedVertex73M0S07.base) p2 := by
  unfold projection; decide
private def pkt2 (a : Fin 24) : Packet true (doubled MixedVertex73M0S07.base) (p2 a) 1 where
  size := 24
  width := _
  atlas := MixedFan73T02.atlas
  bank := MixedFan73T02Sep.bank
  checked := MixedFan73T02.checked
  separated := MixedFan73T02Sep.separated
  image := p2
  preserves := law2
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p3 (t : Fin 20) : Fin 88 × Bool := (if t.val<10 then (if t.val<5 then (if t.val<2 then (if t.val<1 then (38,false) else (38,true)) else (if t.val<3 then (35,false) else (if t.val<4 then (39,false) else (35,true)))) else (if t.val<7 then (if t.val<6 then (39,true) else (34,false)) else (if t.val<8 then (42,false) else (if t.val<9 then (34,true) else (42,true))))) else (if t.val<15 then (if t.val<12 then (if t.val<11 then (36,false) else (43,false)) else (if t.val<13 then (36,true) else (if t.val<14 then (43,true) else (37,false)))) else (if t.val<17 then (if t.val<16 then (41,false) else (37,true)) else (if t.val<18 then (41,true) else (if t.val<19 then (40,false) else (40,true))))))
private theorem law3 : projection MixedFan73T03.atlas (doubled MixedVertex73M0S07.base) p3 := by
  unfold projection; decide
private def pkt3 (a : Fin 20) : Packet true (doubled MixedVertex73M0S07.base) (p3 a) 1 where
  size := 20
  width := _
  atlas := MixedFan73T03.atlas
  bank := MixedFan73T03Sep.bank
  checked := MixedFan73T03.checked
  separated := MixedFan73T03Sep.separated
  image := p3
  preserves := law3
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p4 (t : Fin 20) : Fin 88 × Bool := (if t.val<10 then (if t.val<5 then (if t.val<2 then (if t.val<1 then (48,false) else (48,true)) else (if t.val<3 then (45,false) else (if t.val<4 then (49,false) else (45,true)))) else (if t.val<7 then (if t.val<6 then (49,true) else (44,false)) else (if t.val<8 then (52,false) else (if t.val<9 then (44,true) else (52,true))))) else (if t.val<15 then (if t.val<12 then (if t.val<11 then (46,false) else (53,false)) else (if t.val<13 then (46,true) else (if t.val<14 then (53,true) else (47,false)))) else (if t.val<17 then (if t.val<16 then (51,false) else (47,true)) else (if t.val<18 then (51,true) else (if t.val<19 then (50,false) else (50,true))))))
private theorem law4 : projection MixedFan73T03.atlas (doubled MixedVertex73M0S07.base) p4 := by
  unfold projection; decide
private def pkt4 (a : Fin 20) : Packet true (doubled MixedVertex73M0S07.base) (p4 a) 1 where
  size := 20
  width := _
  atlas := MixedFan73T03.atlas
  bank := MixedFan73T03Sep.bank
  checked := MixedFan73T03.checked
  separated := MixedFan73T03Sep.separated
  image := p4
  preserves := law4
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p5 (t : Fin 24) : Fin 88 × Bool := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then (54,false) else (if t.val<2 then (54,true) else (56,false))) else (if t.val<4 then (55,false) else (if t.val<5 then (56,true) else (55,true)))) else (if t.val<9 then (if t.val<7 then (57,false) else (if t.val<8 then (58,false) else (57,true))) else (if t.val<10 then (58,true) else (if t.val<11 then (60,false) else (59,false))))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then (60,true) else (if t.val<14 then (59,true) else (61,false))) else (if t.val<16 then (62,false) else (if t.val<17 then (61,true) else (62,true)))) else (if t.val<21 then (if t.val<19 then (64,false) else (if t.val<20 then (63,false) else (64,true))) else (if t.val<22 then (63,true) else (if t.val<23 then (65,false) else (65,true))))))
private theorem law5 : projection MixedFan73T02.atlas (doubled MixedVertex73M0S07.base) p5 := by
  unfold projection; decide
private def pkt5 (a : Fin 24) : Packet true (doubled MixedVertex73M0S07.base) (p5 a) 1 where
  size := 24
  width := _
  atlas := MixedFan73T02.atlas
  bank := MixedFan73T02Sep.bank
  checked := MixedFan73T02.checked
  separated := MixedFan73T02Sep.separated
  image := p5
  preserves := law5
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p6 (t : Fin 24) : Fin 88 × Bool := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then (66,false) else (if t.val<2 then (66,true) else (68,false))) else (if t.val<4 then (67,false) else (if t.val<5 then (68,true) else (67,true)))) else (if t.val<9 then (if t.val<7 then (69,false) else (if t.val<8 then (70,false) else (69,true))) else (if t.val<10 then (70,true) else (if t.val<11 then (72,false) else (71,false))))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then (72,true) else (if t.val<14 then (71,true) else (73,false))) else (if t.val<16 then (74,false) else (if t.val<17 then (73,true) else (74,true)))) else (if t.val<21 then (if t.val<19 then (76,false) else (if t.val<20 then (75,false) else (76,true))) else (if t.val<22 then (75,true) else (if t.val<23 then (77,false) else (77,true))))))
private theorem law6 : projection MixedFan73T04.atlas (doubled MixedVertex73M0S07.base) p6 := by
  unfold projection; decide
private def pkt6 (a : Fin 24) : Packet true (doubled MixedVertex73M0S07.base) (p6 a) 1 where
  size := 24
  width := _
  atlas := MixedFan73T04.atlas
  bank := MixedFan73T04Sep.bank
  checked := MixedFan73T04.checked
  separated := MixedFan73T04Sep.separated
  image := p6
  preserves := law6
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p7 (t : Fin 20) : Fin 88 × Bool := (if t.val<10 then (if t.val<5 then (if t.val<2 then (if t.val<1 then (85,false) else (85,true)) else (if t.val<3 then (87,false) else (if t.val<4 then (84,false) else (87,true)))) else (if t.val<7 then (if t.val<6 then (84,true) else (86,false)) else (if t.val<8 then (81,false) else (if t.val<9 then (86,true) else (81,true))))) else (if t.val<15 then (if t.val<12 then (if t.val<11 then (83,false) else (80,false)) else (if t.val<13 then (83,true) else (if t.val<14 then (80,true) else (82,false)))) else (if t.val<17 then (if t.val<16 then (78,false) else (82,true)) else (if t.val<18 then (78,true) else (if t.val<19 then (79,false) else (79,true))))))
private theorem law7 : projection MixedFan73T01.atlas (doubled MixedVertex73M0S07.base) p7 := by
  unfold projection; decide
private def pkt7 (a : Fin 20) : Packet true (doubled MixedVertex73M0S07.base) (p7 a) 1 where
  size := 20
  width := _
  atlas := MixedFan73T01.atlas
  bank := MixedFan73T01Sep.bank
  checked := MixedFan73T01.checked
  separated := MixedFan73T01Sep.separated
  image := p7
  preserves := law7
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def edges (t : Fin 30) : List (Fin 88 × Fin 88) := (if t.val<15 then (if t.val<7 then (if t.val<3 then (if t.val<1 then MixedEdge73M0S07P00.edges0 else (if t.val<2 then MixedEdge73M0S07P00.edges1 else MixedEdge73M0S07P00.edges2)) else (if t.val<5 then (if t.val<4 then MixedEdge73M0S07P00.edges3 else MixedEdge73M0S07P00.edges4) else (if t.val<6 then MixedEdge73M0S07P00.edges5 else MixedEdge73M0S07P00.edges6))) else (if t.val<11 then (if t.val<9 then (if t.val<8 then MixedEdge73M0S07P00.edges7 else MixedEdge73M0S07P00.edges8) else (if t.val<10 then MixedEdge73M0S07P00.edges9 else MixedEdge73M0S07P00.edges10)) else (if t.val<13 then (if t.val<12 then MixedEdge73M0S07P00.edges11 else MixedEdge73M0S07P01.edges0) else (if t.val<14 then MixedEdge73M0S07P01.edges1 else MixedEdge73M0S07P01.edges2)))) else (if t.val<22 then (if t.val<18 then (if t.val<16 then MixedEdge73M0S07P01.edges3 else (if t.val<17 then MixedEdge73M0S07P01.edges4 else MixedEdge73M0S07P01.edges5)) else (if t.val<20 then (if t.val<19 then MixedEdge73M0S07P01.edges6 else MixedEdge73M0S07P01.edges7) else (if t.val<21 then MixedEdge73M0S07P01.edges8 else MixedEdge73M0S07P01.edges9))) else (if t.val<26 then (if t.val<24 then (if t.val<23 then MixedEdge73M0S07P01.edges10 else MixedEdge73M0S07P01.edges11) else (if t.val<25 then MixedEdge73M0S07P02.edges0 else MixedEdge73M0S07P02.edges1)) else (if t.val<28 then (if t.val<27 then MixedEdge73M0S07P02.edges2 else MixedEdge73M0S07P02.edges3) else (if t.val<29 then MixedEdge73M0S07P02.edges4 else MixedEdge73M0S07P02.edges5)))))
private theorem good (p : Fin 30) : checksOption MixedVertex73M0S07.base (edges p) := by
  fin_cases p
  · exact MixedEdge73M0S07P00.test0
  · exact MixedEdge73M0S07P00.test1
  · exact MixedEdge73M0S07P00.test2
  · exact MixedEdge73M0S07P00.test3
  · exact MixedEdge73M0S07P00.test4
  · exact MixedEdge73M0S07P00.test5
  · exact MixedEdge73M0S07P00.test6
  · exact MixedEdge73M0S07P00.test7
  · exact MixedEdge73M0S07P00.test8
  · exact MixedEdge73M0S07P00.test9
  · exact MixedEdge73M0S07P00.test10
  · exact MixedEdge73M0S07P00.test11
  · exact MixedEdge73M0S07P01.test0
  · exact MixedEdge73M0S07P01.test1
  · exact MixedEdge73M0S07P01.test2
  · exact MixedEdge73M0S07P01.test3
  · exact MixedEdge73M0S07P01.test4
  · exact MixedEdge73M0S07P01.test5
  · exact MixedEdge73M0S07P01.test6
  · exact MixedEdge73M0S07P01.test7
  · exact MixedEdge73M0S07P01.test8
  · exact MixedEdge73M0S07P01.test9
  · exact MixedEdge73M0S07P01.test10
  · exact MixedEdge73M0S07P01.test11
  · exact MixedEdge73M0S07P02.test0
  · exact MixedEdge73M0S07P02.test1
  · exact MixedEdge73M0S07P02.test2
  · exact MixedEdge73M0S07P02.test3
  · exact MixedEdge73M0S07P02.test4
  · exact MixedEdge73M0S07P02.test5
theorem base_valid : Valid true MixedVertex73M0S07.base := by unfold Valid; decide
theorem base_fixed : ∀ a,MixedVertex73M0S07.base.next a 0=a := by decide
theorem rings (s : Fin 88) : Nonempty (Packet true (doubled MixedVertex73M0S07.base) (s,false) 1) := by
  fin_cases s
  · exact ⟨pkt0 0⟩
  · exact ⟨pkt0 3⟩
  · exact ⟨pkt0 2⟩
  · exact ⟨pkt0 6⟩
  · exact ⟨pkt0 7⟩
  · exact ⟨pkt0 11⟩
  · exact ⟨pkt0 10⟩
  · exact ⟨pkt0 14⟩
  · exact ⟨pkt0 15⟩
  · exact ⟨pkt0 18⟩
  · exact ⟨pkt1 0⟩
  · exact ⟨pkt1 3⟩
  · exact ⟨pkt1 2⟩
  · exact ⟨pkt1 6⟩
  · exact ⟨pkt1 7⟩
  · exact ⟨pkt1 11⟩
  · exact ⟨pkt1 10⟩
  · exact ⟨pkt1 14⟩
  · exact ⟨pkt1 15⟩
  · exact ⟨pkt1 19⟩
  · exact ⟨pkt1 18⟩
  · exact ⟨pkt1 22⟩
  · exact ⟨pkt2 18⟩
  · exact ⟨pkt2 22⟩
  · exact ⟨pkt2 14⟩
  · exact ⟨pkt2 10⟩
  · exact ⟨pkt2 19⟩
  · exact ⟨pkt2 15⟩
  · exact ⟨pkt2 6⟩
  · exact ⟨pkt2 2⟩
  · exact ⟨pkt2 11⟩
  · exact ⟨pkt2 7⟩
  · exact ⟨pkt2 0⟩
  · exact ⟨pkt2 3⟩
  · exact ⟨pkt3 6⟩
  · exact ⟨pkt3 2⟩
  · exact ⟨pkt3 10⟩
  · exact ⟨pkt3 14⟩
  · exact ⟨pkt3 0⟩
  · exact ⟨pkt3 3⟩
  · exact ⟨pkt3 18⟩
  · exact ⟨pkt3 15⟩
  · exact ⟨pkt3 7⟩
  · exact ⟨pkt3 11⟩
  · exact ⟨pkt4 6⟩
  · exact ⟨pkt4 2⟩
  · exact ⟨pkt4 10⟩
  · exact ⟨pkt4 14⟩
  · exact ⟨pkt4 0⟩
  · exact ⟨pkt4 3⟩
  · exact ⟨pkt4 18⟩
  · exact ⟨pkt4 15⟩
  · exact ⟨pkt4 7⟩
  · exact ⟨pkt4 11⟩
  · exact ⟨pkt5 0⟩
  · exact ⟨pkt5 3⟩
  · exact ⟨pkt5 2⟩
  · exact ⟨pkt5 6⟩
  · exact ⟨pkt5 7⟩
  · exact ⟨pkt5 11⟩
  · exact ⟨pkt5 10⟩
  · exact ⟨pkt5 14⟩
  · exact ⟨pkt5 15⟩
  · exact ⟨pkt5 19⟩
  · exact ⟨pkt5 18⟩
  · exact ⟨pkt5 22⟩
  · exact ⟨pkt6 0⟩
  · exact ⟨pkt6 3⟩
  · exact ⟨pkt6 2⟩
  · exact ⟨pkt6 6⟩
  · exact ⟨pkt6 7⟩
  · exact ⟨pkt6 11⟩
  · exact ⟨pkt6 10⟩
  · exact ⟨pkt6 14⟩
  · exact ⟨pkt6 15⟩
  · exact ⟨pkt6 19⟩
  · exact ⟨pkt6 18⟩
  · exact ⟨pkt6 22⟩
  · exact ⟨pkt7 15⟩
  · exact ⟨pkt7 18⟩
  · exact ⟨pkt7 11⟩
  · exact ⟨pkt7 7⟩
  · exact ⟨pkt7 14⟩
  · exact ⟨pkt7 10⟩
  · exact ⟨pkt7 3⟩
  · exact ⟨pkt7 0⟩
  · exact ⟨pkt7 6⟩
  · exact ⟨pkt7 2⟩
def offers (i : Fin 30) := lookupEdge (edges i)
theorem family (picks : List (Fin 30)) :
    let z := reciprocal (select (picks.map offers)); let V := withZero MixedVertex73M0S07.base z
    Valid true V ∧ (∀ s,Nonempty (Packet true V s 0)) ∧ ∀ s,Nonempty (Packet true V s 1) := by
  have h (f) (mem : f∈picks.map offers) : partialColor MixedVertex73M0S07.base f ∧ partialCommutes MixedVertex73M0S07.base f := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact option_laws MixedVertex73M0S07.base base_valid (edges i) (good i)
  have result := menu_charts MixedVertex73M0S07.base base_valid base_fixed (picks.map offers) (fun f m=>(h f m).1) (fun f m=>(h f m).2) rings
  exact ⟨result.1,MixedVertex73M0S07.charts _,result.2⟩
end
end SquareHex.MixedMoves.MixedEdge73M0S07
#print axioms SquareHex.MixedMoves.MixedEdge73M0S07.family
