import MixedEdge40M1S08P00
import MixedFan40T03Sep
namespace SquareHex.MixedMoves.MixedEdge40M1S08
open Template VertexCompletions EdgeCompletions
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
private def p0 (t : Fin 20) : Fin 30 × Bool := (if t.val<10 then (if t.val<5 then (if t.val<2 then (if t.val<1 then (2,false) else (2,true)) else (if t.val<3 then (3,false) else (if t.val<4 then (1,false) else (3,true)))) else (if t.val<7 then (if t.val<6 then (1,true) else (4,false)) else (if t.val<8 then (0,false) else (if t.val<9 then (4,true) else (0,true))))) else (if t.val<15 then (if t.val<12 then (if t.val<11 then (4,false) else (0,false)) else (if t.val<13 then (4,true) else (if t.val<14 then (0,true) else (3,false)))) else (if t.val<17 then (if t.val<16 then (1,false) else (3,true)) else (if t.val<18 then (1,true) else (if t.val<19 then (2,false) else (2,true))))))
private theorem law0 : projection MixedFan40T03.atlas (doubled MixedVertex40M1S08.base) p0 := by
  unfold projection; decide
private def pkt0 (a : Fin 20) : Packet false (doubled MixedVertex40M1S08.base) (p0 a) 1 where
  size := 20
  width := _
  atlas := MixedFan40T03.atlas
  bank := MixedFan40T03Sep.bank
  checked := MixedFan40T03.checked
  separated := MixedFan40T03Sep.separated
  image := p0
  preserves := law0
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p1 (t : Fin 20) : Fin 30 × Bool := (if t.val<10 then (if t.val<5 then (if t.val<2 then (if t.val<1 then (7,false) else (7,true)) else (if t.val<3 then (8,false) else (if t.val<4 then (6,false) else (8,true)))) else (if t.val<7 then (if t.val<6 then (6,true) else (9,false)) else (if t.val<8 then (5,false) else (if t.val<9 then (9,true) else (5,true))))) else (if t.val<15 then (if t.val<12 then (if t.val<11 then (9,false) else (5,false)) else (if t.val<13 then (9,true) else (if t.val<14 then (5,true) else (8,false)))) else (if t.val<17 then (if t.val<16 then (6,false) else (8,true)) else (if t.val<18 then (6,true) else (if t.val<19 then (7,false) else (7,true))))))
private theorem law1 : projection MixedFan40T03.atlas (doubled MixedVertex40M1S08.base) p1 := by
  unfold projection; decide
private def pkt1 (a : Fin 20) : Packet false (doubled MixedVertex40M1S08.base) (p1 a) 1 where
  size := 20
  width := _
  atlas := MixedFan40T03.atlas
  bank := MixedFan40T03Sep.bank
  checked := MixedFan40T03.checked
  separated := MixedFan40T03Sep.separated
  image := p1
  preserves := law1
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p2 (t : Fin 20) : Fin 30 × Bool := (if t.val<10 then (if t.val<5 then (if t.val<2 then (if t.val<1 then (16,false) else (16,true)) else (if t.val<3 then (11,false) else (if t.val<4 then (17,false) else (11,true)))) else (if t.val<7 then (if t.val<6 then (17,true) else (10,false)) else (if t.val<8 then (19,false) else (if t.val<9 then (10,true) else (19,true))))) else (if t.val<15 then (if t.val<12 then (if t.val<11 then (12,false) else (18,false)) else (if t.val<13 then (12,true) else (if t.val<14 then (18,true) else (13,false)))) else (if t.val<17 then (if t.val<16 then (15,false) else (13,true)) else (if t.val<18 then (15,true) else (if t.val<19 then (14,false) else (14,true))))))
private theorem law2 : projection MixedFan40T03.atlas (doubled MixedVertex40M1S08.base) p2 := by
  unfold projection; decide
private def pkt2 (a : Fin 20) : Packet false (doubled MixedVertex40M1S08.base) (p2 a) 1 where
  size := 20
  width := _
  atlas := MixedFan40T03.atlas
  bank := MixedFan40T03Sep.bank
  checked := MixedFan40T03.checked
  separated := MixedFan40T03Sep.separated
  image := p2
  preserves := law2
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def p3 (t : Fin 20) : Fin 30 × Bool := (if t.val<10 then (if t.val<5 then (if t.val<2 then (if t.val<1 then (20,false) else (20,true)) else (if t.val<3 then (22,false) else (if t.val<4 then (21,false) else (22,true)))) else (if t.val<7 then (if t.val<6 then (21,true) else (23,false)) else (if t.val<8 then (24,false) else (if t.val<9 then (23,true) else (24,true))))) else (if t.val<15 then (if t.val<12 then (if t.val<11 then (26,false) else (25,false)) else (if t.val<13 then (26,true) else (if t.val<14 then (25,true) else (27,false)))) else (if t.val<17 then (if t.val<16 then (28,false) else (27,true)) else (if t.val<18 then (28,true) else (if t.val<19 then (29,false) else (29,true))))))
private theorem law3 : projection MixedFan40T03.atlas (doubled MixedVertex40M1S08.base) p3 := by
  unfold projection; decide
private def pkt3 (a : Fin 20) : Packet false (doubled MixedVertex40M1S08.base) (p3 a) 1 where
  size := 20
  width := _
  atlas := MixedFan40T03.atlas
  bank := MixedFan40T03Sep.bank
  checked := MixedFan40T03.checked
  separated := MixedFan40T03Sep.separated
  image := p3
  preserves := law3
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def edges (t : Fin 9) : List (Fin 30 × Fin 30) := (if t.val<4 then (if t.val<2 then (if t.val<1 then MixedEdge40M1S08P00.edges0 else MixedEdge40M1S08P00.edges1) else (if t.val<3 then MixedEdge40M1S08P00.edges2 else MixedEdge40M1S08P00.edges3)) else (if t.val<6 then (if t.val<5 then MixedEdge40M1S08P00.edges4 else MixedEdge40M1S08P00.edges5) else (if t.val<7 then MixedEdge40M1S08P00.edges6 else (if t.val<8 then MixedEdge40M1S08P00.edges7 else MixedEdge40M1S08P00.edges8))))
private theorem good (p : Fin 9) : checksOption MixedVertex40M1S08.base (edges p) := by
  fin_cases p
  · exact MixedEdge40M1S08P00.test0
  · exact MixedEdge40M1S08P00.test1
  · exact MixedEdge40M1S08P00.test2
  · exact MixedEdge40M1S08P00.test3
  · exact MixedEdge40M1S08P00.test4
  · exact MixedEdge40M1S08P00.test5
  · exact MixedEdge40M1S08P00.test6
  · exact MixedEdge40M1S08P00.test7
  · exact MixedEdge40M1S08P00.test8
theorem base_valid : Valid false MixedVertex40M1S08.base := by unfold Valid; decide
theorem base_fixed : ∀ a,MixedVertex40M1S08.base.next a 0=a := by decide
theorem rings (s : Fin 30) : Nonempty (Packet false (doubled MixedVertex40M1S08.base) (s,false) 1) := by
  fin_cases s
  · exact ⟨pkt0 7⟩
  · exact ⟨pkt0 3⟩
  · exact ⟨pkt0 0⟩
  · exact ⟨pkt0 2⟩
  · exact ⟨pkt0 6⟩
  · exact ⟨pkt1 7⟩
  · exact ⟨pkt1 3⟩
  · exact ⟨pkt1 0⟩
  · exact ⟨pkt1 2⟩
  · exact ⟨pkt1 6⟩
  · exact ⟨pkt2 6⟩
  · exact ⟨pkt2 2⟩
  · exact ⟨pkt2 10⟩
  · exact ⟨pkt2 14⟩
  · exact ⟨pkt2 18⟩
  · exact ⟨pkt2 15⟩
  · exact ⟨pkt2 0⟩
  · exact ⟨pkt2 3⟩
  · exact ⟨pkt2 11⟩
  · exact ⟨pkt2 7⟩
  · exact ⟨pkt3 0⟩
  · exact ⟨pkt3 3⟩
  · exact ⟨pkt3 2⟩
  · exact ⟨pkt3 6⟩
  · exact ⟨pkt3 7⟩
  · exact ⟨pkt3 11⟩
  · exact ⟨pkt3 10⟩
  · exact ⟨pkt3 14⟩
  · exact ⟨pkt3 15⟩
  · exact ⟨pkt3 18⟩
def offers (i : Fin 9) := lookupEdge (edges i)
theorem family (picks : List (Fin 9)) :
    let z := reciprocal (select (picks.map offers)); let V := withZero MixedVertex40M1S08.base z
    Valid false V ∧ (∀ s,Nonempty (Packet false V s 0)) ∧ ∀ s,Nonempty (Packet false V s 1) := by
  have h (f) (mem : f∈picks.map offers) : partialColor MixedVertex40M1S08.base f ∧ partialCommutes MixedVertex40M1S08.base f := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact option_laws MixedVertex40M1S08.base base_valid (edges i) (good i)
  have result := menu_charts MixedVertex40M1S08.base base_valid base_fixed (picks.map offers) (fun f m=>(h f m).1) (fun f m=>(h f m).2) rings
  exact ⟨result.1,MixedVertex40M1S08.charts _,result.2⟩
end
end SquareHex.MixedMoves.MixedEdge40M1S08
#print axioms SquareHex.MixedMoves.MixedEdge40M1S08.family
