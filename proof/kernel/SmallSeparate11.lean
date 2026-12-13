import SmallRepresentatives
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem old11 (c : Census.Core) : ¬ Census.FullMaps (rep 11).family (Census.coreFamily c) := by
  apply Model.outside
  · intro j;fin_cases j <;> decide +kernel
  · intro j;fin_cases j <;> decide +kernel
  · intro j;fin_cases j <;> decide +kernel
theorem apart11 (j : Fin 13) (ne : (11:Fin 13)≠j) : ¬ Census.FullMaps (rep 11).family (rep j).family := by
  apply Model.separates
  fin_cases j
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · contradiction
  · decide +kernel
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.old11
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.apart11
