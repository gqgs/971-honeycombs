import E08Difference
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.R12.X06
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem answer0 : Occurs Tests.p0 T (mask 6) := ⟨0,by decide +kernel⟩
private theorem answer1 : ¬Occurs Tests.p1 T (mask 6) := by decide +kernel
private theorem answer2 : ¬Occurs Tests.p26 T (mask 6) := by decide +kernel
private theorem answer3 : ¬Occurs Tests.p34 T (mask 6) := by decide +kernel
private theorem answer4 : ¬Occurs Tests.p2 T (mask 6) := by decide +kernel
private theorem answer5 : Occurs Tests.p11 T (mask 6) := ⟨86,by decide +kernel⟩
private theorem answer6 : Occurs Tests.p39 T (mask 6) := ⟨105,by decide +kernel⟩
theorem observed : Tests.tree.eval T (mask 6)=18 := by
  calc
    Tests.tree.eval T (mask 6) = (Tests.n1).eval T (mask 6) := if_pos answer0
    _ = (Tests.n33).eval T (mask 6) := if_neg answer1
    _ = (Tests.n51).eval T (mask 6) := if_neg answer2
    _ = (Tests.n60).eval T (mask 6) := if_neg answer3
    _ = (Tests.n64).eval T (mask 6) := if_neg answer4
    _ = (Tests.n65).eval T (mask 6) := if_pos answer5
    _ = 18 := if_pos answer6
def witness : Probe := .ask [3,2,1,3,2,1,3,2,1,3,2,1,3,2,3,2] 2 true (.ask [3,2,1,3,2,1,3,2,1,3,2] 0 false (.ask [3,2,3,2] 3 false (.ask [1,3,2,1,3,2,1,3,2] 2 false (.ask [1,2,3,2,1,3,2,1,3,2] 2 false (.leaf true) (.leaf false)) (.leaf false)) (.leaf false)) (.leaf false)) (.leaf false)
theorem yes : witness.run T (mask 6) 0=true := by decide +kernel
theorem old_no : ∀ a,witness.run raw018.T raw018.mask a=false := by decide +kernel
theorem other_no (j : Fin 12) (h : j≠6) : ∀ a,witness.run T (mask j) a=false := by
  fin_cases j <;> first | contradiction | decide +kernel
def test : Difference 6 where
  key := 18
  probe := witness
  observed := observed
  yes := yes
  no := old_no
  other := other_no
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.R12.X06
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.R12.X06.test
