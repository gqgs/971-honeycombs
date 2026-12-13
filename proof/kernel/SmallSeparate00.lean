import SmallRepresentatives
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem old0 (c : Census.Core) : ¬ Census.FullMaps (rep 0).family (Census.coreFamily c) := by
  apply Model.outside
  · intro j;fin_cases j <;> decide +kernel
  · intro j;fin_cases j <;> decide +kernel
  · intro j;fin_cases j <;> decide +kernel
theorem apart0 (j : Fin 13) (ne : (0:Fin 13)≠j) : ¬ Census.FullMaps (rep 0).family (rep j).family := by
  apply Model.separates
  fin_cases j
  · contradiction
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
  · decide +kernel
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.old0
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.apart0
