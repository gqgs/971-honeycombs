import SevenRepresentatives
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem outside4 (i : Small.Reference) : ¬ Census.FullMaps (newRep 4).family (Small.refBody i) := by
  cases i with
  | inl c=>apply Model.outside <;> intro j <;> fin_cases j <;> decide +kernel
  | inr j=>apply Model.separates;fin_cases j <;> decide +kernel
theorem apart4 (j : Fin 5) (ne : (4:Fin 5)≠j) : ¬ Census.FullMaps (newRep 4).family (newRep j).family := by
  apply Model.separates;fin_cases j
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · contradiction
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven.outside4
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven.apart4
