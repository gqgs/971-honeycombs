import E01MaterialsData
namespace SquareHex.MixedMoves.E01MaterialDictionary
open Marked.NativeWalls.MaterialCloud Canonical.ConvexRegions.ReturnCodes
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem move8 : ∀ e,(h : D.target 8 e<K) → checked true e (D.vec 8) (D.vec ⟨_,h⟩) := by decide +kernel
theorem move9 : ∀ e,(h : D.target 9 e<K) → checked true e (D.vec 9) (D.vec ⟨_,h⟩) := by decide +kernel
theorem move10 : ∀ e,(h : D.target 10 e<K) → checked true e (D.vec 10) (D.vec ⟨_,h⟩) := by decide +kernel
theorem move11 : ∀ e,(h : D.target 11 e<K) → checked true e (D.vec 11) (D.vec ⟨_,h⟩) := by decide +kernel
theorem move12 : ∀ e,(h : D.target 12 e<K) → checked true e (D.vec 12) (D.vec ⟨_,h⟩) := by decide +kernel
theorem move13 : ∀ e,(h : D.target 13 e<K) → checked true e (D.vec 13) (D.vec ⟨_,h⟩) := by decide +kernel
theorem move14 : ∀ e,(h : D.target 14 e<K) → checked true e (D.vec 14) (D.vec ⟨_,h⟩) := by decide +kernel
theorem move15 : ∀ e,(h : D.target 15 e<K) → checked true e (D.vec 15) (D.vec ⟨_,h⟩) := by decide +kernel
end
end SquareHex.MixedMoves.E01MaterialDictionary
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move8
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move9
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move10
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move11
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move12
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move13
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move14
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move15
