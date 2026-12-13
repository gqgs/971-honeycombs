import SevenRepresentatives
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem outside1 (i : Small.Reference) : ¬ Census.FullMaps (newRep 1).family (Small.refBody i) := by
  cases i with
  | inl c=>apply Model.outside <;> intro j <;> fin_cases j <;> decide +kernel
  | inr j=>apply Model.separates;fin_cases j <;> decide +kernel
theorem apart1 (j : Fin 5) (ne : (1:Fin 5)≠j) : ¬ Census.FullMaps (newRep 1).family (newRep j).family := by
  apply Model.separates;fin_cases j
  · decide +kernel
  · contradiction
  · decide +kernel
  · decide +kernel
  · decide +kernel
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven.outside1
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven.apart1
