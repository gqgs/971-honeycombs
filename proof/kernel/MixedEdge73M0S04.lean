import MixedEdge73M0S04P00
import MixedEdge73M0S04P01
import MixedFan73T01Sep
import MixedFan73T02Sep
import MixedFan73T03Sep
import MixedFan73T04Sep
namespace SquareHex.MixedMoves.MixedEdge73M0S04
open Template VertexCompletions EdgeCompletions
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
private def p0 (t : Fin 20) : Fin 66 × Bool := (if t.val<10 then (if t.val<5 then (if t.val<2 then (if t.val<1 then (0,false) else (0,true)) else (if t.val<3 then (0,false) else (if t.val<4 then (1,false) else (0,true)))) else (if t.val<7 then (if t.val<6 then (1,true) else (1,false)) else (if t.val<8 then (2,false) else (if t.val<9 then (1,true) else (2,true))))) else (if t.val<15 then (if t.val<12 then (if t.val<11 then (2,false) else (3,false)) else (if t.val<13 then (2,true) else (if t.val<14 then (3,true) else (3,false)))) else (if t.val<17 then (if t.val<16 then (4,false) else (3,true)) else (if t.val<18 then (4,true) else (if t.val<19 then (4,false) else (4,true))))))
private theorem law0 : projection MixedFan73T01.atlas (doubled MixedVertex73M0S04.base) p0 := by
  unfold projection; decide
private def pkt0 (a : Fin 20) : Packet true (doubled MixedVertex73M0S04.base) (p0 a) 1 where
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

private def p1 (t : Fin 20) : Fin 66 × Bool := (if t.val<10 then (if t.val<5 then (if t.val<2 then (if t.val<1 then (5,false) else (5,true)) else (if t.val<3 then (7,false) else (if t.val<4 then (6,false) else (7,true)))) else (if t.val<7 then (if t.val<6 then (6,true) else (8,false)) else (if t.val<8 then (9,false) else (if t.val<9 then (8,true) else (9,true))))) else (if t.val<15 then (if t.val<12 then (if t.val<11 then (11,false) else (10,false)) else (if t.val<13 then (11,true) else (if t.val<14 then (10,true) else (12,false)))) else (if t.val<17 then (if t.val<16 then (13,false) else (12,true)) else (if t.val<18 then (13,true) else (if t.val<19 then (14,false) else (14,true))))))
private theorem law1 : projection MixedFan73T01.atlas (doubled MixedVertex73M0S04.base) p1 := by
  unfold projection; decide
private def pkt1 (a : Fin 20) : Packet true (doubled MixedVertex73M0S04.base) (p1 a) 1 where
  size := 20
  width := _
  atlas := MixedFan73T01.atlas
  bank := MixedFan73T01Sep.bank
  checked := MixedFan73T01.checked
  separated := MixedFan73T01Sep.separated
  image := p1
  preserves := law1
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p2 (t : Fin 24) : Fin 66 × Bool := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then (15,false) else (if t.val<2 then (15,true) else (17,false))) else (if t.val<4 then (16,false) else (if t.val<5 then (17,true) else (16,true)))) else (if t.val<9 then (if t.val<7 then (18,false) else (if t.val<8 then (19,false) else (18,true))) else (if t.val<10 then (19,true) else (if t.val<11 then (21,false) else (20,false))))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then (21,true) else (if t.val<14 then (20,true) else (22,false))) else (if t.val<16 then (23,false) else (if t.val<17 then (22,true) else (23,true)))) else (if t.val<21 then (if t.val<19 then (25,false) else (if t.val<20 then (24,false) else (25,true))) else (if t.val<22 then (24,true) else (if t.val<23 then (26,false) else (26,true))))))
private theorem law2 : projection MixedFan73T04.atlas (doubled MixedVertex73M0S04.base) p2 := by
  unfold projection; decide
private def pkt2 (a : Fin 24) : Packet true (doubled MixedVertex73M0S04.base) (p2 a) 1 where
  size := 24
  width := _
  atlas := MixedFan73T04.atlas
  bank := MixedFan73T04Sep.bank
  checked := MixedFan73T04.checked
  separated := MixedFan73T04Sep.separated
  image := p2
  preserves := law2
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p3 (t : Fin 24) : Fin 66 × Bool := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then (27,false) else (if t.val<2 then (27,true) else (27,false))) else (if t.val<4 then (28,false) else (if t.val<5 then (27,true) else (28,true)))) else (if t.val<9 then (if t.val<7 then (28,false) else (if t.val<8 then (29,false) else (28,true))) else (if t.val<10 then (29,true) else (if t.val<11 then (29,false) else (30,false))))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then (29,true) else (if t.val<14 then (30,true) else (30,false))) else (if t.val<16 then (31,false) else (if t.val<17 then (30,true) else (31,true)))) else (if t.val<21 then (if t.val<19 then (31,false) else (if t.val<20 then (32,false) else (31,true))) else (if t.val<22 then (32,true) else (if t.val<23 then (32,false) else (32,true))))))
private theorem law3 : projection MixedFan73T04.atlas (doubled MixedVertex73M0S04.base) p3 := by
  unfold projection; decide
private def pkt3 (a : Fin 24) : Packet true (doubled MixedVertex73M0S04.base) (p3 a) 1 where
  size := 24
  width := _
  atlas := MixedFan73T04.atlas
  bank := MixedFan73T04Sep.bank
  checked := MixedFan73T04.checked
  separated := MixedFan73T04Sep.separated
  image := p3
  preserves := law3
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p4 (t : Fin 24) : Fin 66 × Bool := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then (38,false) else (if t.val<2 then (38,true) else (37,false))) else (if t.val<4 then (38,false) else (if t.val<5 then (37,true) else (38,true)))) else (if t.val<9 then (if t.val<7 then (36,false) else (if t.val<8 then (37,false) else (36,true))) else (if t.val<10 then (37,true) else (if t.val<11 then (35,false) else (36,false))))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then (35,true) else (if t.val<14 then (36,true) else (34,false))) else (if t.val<16 then (35,false) else (if t.val<17 then (34,true) else (35,true)))) else (if t.val<21 then (if t.val<19 then (33,false) else (if t.val<20 then (34,false) else (33,true))) else (if t.val<22 then (34,true) else (if t.val<23 then (33,false) else (33,true))))))
private theorem law4 : projection MixedFan73T02.atlas (doubled MixedVertex73M0S04.base) p4 := by
  unfold projection; decide
private def pkt4 (a : Fin 24) : Packet true (doubled MixedVertex73M0S04.base) (p4 a) 1 where
  size := 24
  width := _
  atlas := MixedFan73T02.atlas
  bank := MixedFan73T02Sep.bank
  checked := MixedFan73T02.checked
  separated := MixedFan73T02Sep.separated
  image := p4
  preserves := law4
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p5 (t : Fin 24) : Fin 66 × Bool := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then (49,false) else (if t.val<2 then (49,true) else (46,false))) else (if t.val<4 then (50,false) else (if t.val<5 then (46,true) else (50,true)))) else (if t.val<9 then (if t.val<7 then (45,false) else (if t.val<8 then (48,false) else (45,true))) else (if t.val<10 then (48,true) else (if t.val<11 then (42,false) else (47,false))))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then (42,true) else (if t.val<14 then (47,true) else (41,false))) else (if t.val<16 then (44,false) else (if t.val<17 then (41,true) else (44,true)))) else (if t.val<21 then (if t.val<19 then (39,false) else (if t.val<20 then (43,false) else (39,true))) else (if t.val<22 then (43,true) else (if t.val<23 then (40,false) else (40,true))))))
private theorem law5 : projection MixedFan73T02.atlas (doubled MixedVertex73M0S04.base) p5 := by
  unfold projection; decide
private def pkt5 (a : Fin 24) : Packet true (doubled MixedVertex73M0S04.base) (p5 a) 1 where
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

private def p6 (t : Fin 20) : Fin 66 × Bool := (if t.val<10 then (if t.val<5 then (if t.val<2 then (if t.val<1 then (55,false) else (55,true)) else (if t.val<3 then (52,false) else (if t.val<4 then (55,false) else (52,true)))) else (if t.val<7 then (if t.val<6 then (55,true) else (51,false)) else (if t.val<8 then (52,false) else (if t.val<9 then (51,true) else (52,true))))) else (if t.val<15 then (if t.val<12 then (if t.val<11 then (53,false) else (51,false)) else (if t.val<13 then (53,true) else (if t.val<14 then (51,true) else (54,false)))) else (if t.val<17 then (if t.val<16 then (53,false) else (54,true)) else (if t.val<18 then (53,true) else (if t.val<19 then (54,false) else (54,true))))))
private theorem law6 : projection MixedFan73T03.atlas (doubled MixedVertex73M0S04.base) p6 := by
  unfold projection; decide
private def pkt6 (a : Fin 20) : Packet true (doubled MixedVertex73M0S04.base) (p6 a) 1 where
  size := 20
  width := _
  atlas := MixedFan73T03.atlas
  bank := MixedFan73T03Sep.bank
  checked := MixedFan73T03.checked
  separated := MixedFan73T03Sep.separated
  image := p6
  preserves := law6
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p7 (t : Fin 20) : Fin 66 × Bool := (if t.val<10 then (if t.val<5 then (if t.val<2 then (if t.val<1 then (60,false) else (60,true)) else (if t.val<3 then (57,false) else (if t.val<4 then (60,false) else (57,true)))) else (if t.val<7 then (if t.val<6 then (60,true) else (56,false)) else (if t.val<8 then (57,false) else (if t.val<9 then (56,true) else (57,true))))) else (if t.val<15 then (if t.val<12 then (if t.val<11 then (58,false) else (56,false)) else (if t.val<13 then (58,true) else (if t.val<14 then (56,true) else (59,false)))) else (if t.val<17 then (if t.val<16 then (58,false) else (59,true)) else (if t.val<18 then (58,true) else (if t.val<19 then (59,false) else (59,true))))))
private theorem law7 : projection MixedFan73T03.atlas (doubled MixedVertex73M0S04.base) p7 := by
  unfold projection; decide
private def pkt7 (a : Fin 20) : Packet true (doubled MixedVertex73M0S04.base) (p7 a) 1 where
  size := 20
  width := _
  atlas := MixedFan73T03.atlas
  bank := MixedFan73T03Sep.bank
  checked := MixedFan73T03.checked
  separated := MixedFan73T03Sep.separated
  image := p7
  preserves := law7
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p8 (t : Fin 20) : Fin 66 × Bool := (if t.val<10 then (if t.val<5 then (if t.val<2 then (if t.val<1 then (65,false) else (65,true)) else (if t.val<3 then (62,false) else (if t.val<4 then (65,false) else (62,true)))) else (if t.val<7 then (if t.val<6 then (65,true) else (61,false)) else (if t.val<8 then (62,false) else (if t.val<9 then (61,true) else (62,true))))) else (if t.val<15 then (if t.val<12 then (if t.val<11 then (63,false) else (61,false)) else (if t.val<13 then (63,true) else (if t.val<14 then (61,true) else (64,false)))) else (if t.val<17 then (if t.val<16 then (63,false) else (64,true)) else (if t.val<18 then (63,true) else (if t.val<19 then (64,false) else (64,true))))))
private theorem law8 : projection MixedFan73T03.atlas (doubled MixedVertex73M0S04.base) p8 := by
  unfold projection; decide
private def pkt8 (a : Fin 20) : Packet true (doubled MixedVertex73M0S04.base) (p8 a) 1 where
  size := 20
  width := _
  atlas := MixedFan73T03.atlas
  bank := MixedFan73T03Sep.bank
  checked := MixedFan73T03.checked
  separated := MixedFan73T03Sep.separated
  image := p8
  preserves := law8
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def edges (t : Fin 18) : List (Fin 66 × Fin 66) := (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then MixedEdge73M0S04P00.edges0 else MixedEdge73M0S04P00.edges1) else (if t.val<3 then MixedEdge73M0S04P00.edges2 else MixedEdge73M0S04P00.edges3)) else (if t.val<6 then (if t.val<5 then MixedEdge73M0S04P00.edges4 else MixedEdge73M0S04P00.edges5) else (if t.val<7 then MixedEdge73M0S04P00.edges6 else (if t.val<8 then MixedEdge73M0S04P00.edges7 else MixedEdge73M0S04P00.edges8)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then MixedEdge73M0S04P00.edges9 else MixedEdge73M0S04P00.edges10) else (if t.val<12 then MixedEdge73M0S04P00.edges11 else MixedEdge73M0S04P01.edges0)) else (if t.val<15 then (if t.val<14 then MixedEdge73M0S04P01.edges1 else MixedEdge73M0S04P01.edges2) else (if t.val<16 then MixedEdge73M0S04P01.edges3 else (if t.val<17 then MixedEdge73M0S04P01.edges4 else MixedEdge73M0S04P01.edges5)))))
private theorem good (p : Fin 18) : checksOption MixedVertex73M0S04.base (edges p) := by
  fin_cases p
  · exact MixedEdge73M0S04P00.test0
  · exact MixedEdge73M0S04P00.test1
  · exact MixedEdge73M0S04P00.test2
  · exact MixedEdge73M0S04P00.test3
  · exact MixedEdge73M0S04P00.test4
  · exact MixedEdge73M0S04P00.test5
  · exact MixedEdge73M0S04P00.test6
  · exact MixedEdge73M0S04P00.test7
  · exact MixedEdge73M0S04P00.test8
  · exact MixedEdge73M0S04P00.test9
  · exact MixedEdge73M0S04P00.test10
  · exact MixedEdge73M0S04P00.test11
  · exact MixedEdge73M0S04P01.test0
  · exact MixedEdge73M0S04P01.test1
  · exact MixedEdge73M0S04P01.test2
  · exact MixedEdge73M0S04P01.test3
  · exact MixedEdge73M0S04P01.test4
  · exact MixedEdge73M0S04P01.test5
theorem base_valid : Valid true MixedVertex73M0S04.base := by unfold Valid; decide
theorem base_fixed : ∀ a,MixedVertex73M0S04.base.next a 0=a := by decide
theorem rings (s : Fin 66) : Nonempty (Packet true (doubled MixedVertex73M0S04.base) (s,false) 1) := by
  fin_cases s
  · exact ⟨pkt0 0⟩
  · exact ⟨pkt0 3⟩
  · exact ⟨pkt0 7⟩
  · exact ⟨pkt0 11⟩
  · exact ⟨pkt0 15⟩
  · exact ⟨pkt1 0⟩
  · exact ⟨pkt1 3⟩
  · exact ⟨pkt1 2⟩
  · exact ⟨pkt1 6⟩
  · exact ⟨pkt1 7⟩
  · exact ⟨pkt1 11⟩
  · exact ⟨pkt1 10⟩
  · exact ⟨pkt1 14⟩
  · exact ⟨pkt1 15⟩
  · exact ⟨pkt1 18⟩
  · exact ⟨pkt2 0⟩
  · exact ⟨pkt2 3⟩
  · exact ⟨pkt2 2⟩
  · exact ⟨pkt2 6⟩
  · exact ⟨pkt2 7⟩
  · exact ⟨pkt2 11⟩
  · exact ⟨pkt2 10⟩
  · exact ⟨pkt2 14⟩
  · exact ⟨pkt2 15⟩
  · exact ⟨pkt2 19⟩
  · exact ⟨pkt2 18⟩
  · exact ⟨pkt2 22⟩
  · exact ⟨pkt3 0⟩
  · exact ⟨pkt3 3⟩
  · exact ⟨pkt3 7⟩
  · exact ⟨pkt3 11⟩
  · exact ⟨pkt3 15⟩
  · exact ⟨pkt3 19⟩
  · exact ⟨pkt4 18⟩
  · exact ⟨pkt4 14⟩
  · exact ⟨pkt4 10⟩
  · exact ⟨pkt4 6⟩
  · exact ⟨pkt4 2⟩
  · exact ⟨pkt4 0⟩
  · exact ⟨pkt5 18⟩
  · exact ⟨pkt5 22⟩
  · exact ⟨pkt5 14⟩
  · exact ⟨pkt5 10⟩
  · exact ⟨pkt5 19⟩
  · exact ⟨pkt5 15⟩
  · exact ⟨pkt5 6⟩
  · exact ⟨pkt5 2⟩
  · exact ⟨pkt5 11⟩
  · exact ⟨pkt5 7⟩
  · exact ⟨pkt5 0⟩
  · exact ⟨pkt5 3⟩
  · exact ⟨pkt6 6⟩
  · exact ⟨pkt6 2⟩
  · exact ⟨pkt6 10⟩
  · exact ⟨pkt6 14⟩
  · exact ⟨pkt6 0⟩
  · exact ⟨pkt7 6⟩
  · exact ⟨pkt7 2⟩
  · exact ⟨pkt7 10⟩
  · exact ⟨pkt7 14⟩
  · exact ⟨pkt7 0⟩
  · exact ⟨pkt8 6⟩
  · exact ⟨pkt8 2⟩
  · exact ⟨pkt8 10⟩
  · exact ⟨pkt8 14⟩
  · exact ⟨pkt8 0⟩
def offers (i : Fin 18) := lookupEdge (edges i)
theorem family (picks : List (Fin 18)) :
    let z := reciprocal (select (picks.map offers)); let V := withZero MixedVertex73M0S04.base z
    Valid true V ∧ (∀ s,Nonempty (Packet true V s 0)) ∧ ∀ s,Nonempty (Packet true V s 1) := by
  have h (f) (mem : f∈picks.map offers) : partialColor MixedVertex73M0S04.base f ∧ partialCommutes MixedVertex73M0S04.base f := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact option_laws MixedVertex73M0S04.base base_valid (edges i) (good i)
  have result := menu_charts MixedVertex73M0S04.base base_valid base_fixed (picks.map offers) (fun f m=>(h f m).1) (fun f m=>(h f m).2) rings
  exact ⟨result.1,MixedVertex73M0S04.charts _,result.2⟩
end
end SquareHex.MixedMoves.MixedEdge73M0S04
#print axioms SquareHex.MixedMoves.MixedEdge73M0S04.family
