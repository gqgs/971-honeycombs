import SmallRepresentatives
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem old12 (c : Census.Core) : ¬ Census.FullMaps (rep 12).family (Census.coreFamily c) := by
  apply Model.outside
  · intro j;fin_cases j <;> decide +kernel
  · intro j;fin_cases j <;> decide +kernel
  · intro j;fin_cases j <;> decide +kernel
theorem apart12 (j : Fin 13) (ne : (12:Fin 13)≠j) : ¬ Census.FullMaps (rep 12).family (rep j).family := by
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
  · decide +kernel
  · contradiction
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.old12
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.apart12
