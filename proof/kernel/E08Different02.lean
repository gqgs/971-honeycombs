import E08Difference
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.R12.X02
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
private theorem answer0 : Occurs Tests.p0 T (mask 2) := ⟨0,by decide +kernel⟩
private theorem answer1 : Occurs Tests.p1 T (mask 2) := ⟨48,by decide +kernel⟩
private theorem answer2 : ¬Occurs Tests.p2 T (mask 2) := by decide +kernel
private theorem answer3 : Occurs Tests.p17 T (mask 2) := ⟨77,by decide +kernel⟩
private theorem answer4 : Occurs Tests.p12 T (mask 2) := ⟨48,by decide +kernel⟩
private theorem answer5 : Occurs Tests.p18 T (mask 2) := ⟨48,by decide +kernel⟩
private theorem answer6 : Occurs Tests.p19 T (mask 2) := ⟨48,by decide +kernel⟩
theorem observed : Tests.tree.eval T (mask 2)=30 := by
  calc
    Tests.tree.eval T (mask 2) = (Tests.n1).eval T (mask 2) := if_pos answer0
    _ = (Tests.n2).eval T (mask 2) := if_pos answer1
    _ = (Tests.n20).eval T (mask 2) := if_neg answer2
    _ = (Tests.n21).eval T (mask 2) := if_pos answer3
    _ = (Tests.n22).eval T (mask 2) := if_pos answer4
    _ = (Tests.n23).eval T (mask 2) := if_pos answer5
    _ = 30 := if_pos answer6
def witness : Probe := .ask [1,2,3,2,1,3,2,1,3,2] 2 true (.ask [1,3,2,1,3,2,1,3,2] 2 false (.ask [2,3,2,1,3,2,1,3,2] 2 false (.ask [3,2,1,3,2,1,3,2,1,3,2] 0 false (.ask [3,2,1,3,2,1,3,2] 2 false (.ask [3,2,1,3,2,1,3,2,1,3,2,1,3,2,3,2] 2 false (.leaf true) (.leaf false)) (.leaf false)) (.leaf false)) (.leaf false)) (.leaf false)) (.leaf false)
theorem yes : witness.run T (mask 2) 0=true := by decide +kernel
theorem old_no : ∀ a,witness.run raw030.T raw030.mask a=false := by decide +kernel
theorem other_no (j : Fin 12) (h : j≠2) : ∀ a,witness.run T (mask j) a=false := by
  fin_cases j <;> first | contradiction | decide +kernel
def test : Difference 2 where
  key := 30
  probe := witness
  observed := observed
  yes := yes
  no := old_no
  other := other_no
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.R12.X02
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.R12.X02.test
