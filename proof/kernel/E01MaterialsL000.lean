import E01MaterialsData
namespace SquareHex.MixedMoves.E01MaterialDictionary
open Marked.NativeWalls.MaterialCloud Canonical.ConvexRegions.ReturnCodes
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem move0 : ∀ e,(h : D.target 0 e<K) → checked true e (D.vec 0) (D.vec ⟨_,h⟩) := by decide +kernel
theorem move1 : ∀ e,(h : D.target 1 e<K) → checked true e (D.vec 1) (D.vec ⟨_,h⟩) := by decide +kernel
theorem move2 : ∀ e,(h : D.target 2 e<K) → checked true e (D.vec 2) (D.vec ⟨_,h⟩) := by decide +kernel
theorem move3 : ∀ e,(h : D.target 3 e<K) → checked true e (D.vec 3) (D.vec ⟨_,h⟩) := by decide +kernel
theorem move4 : ∀ e,(h : D.target 4 e<K) → checked true e (D.vec 4) (D.vec ⟨_,h⟩) := by decide +kernel
theorem move5 : ∀ e,(h : D.target 5 e<K) → checked true e (D.vec 5) (D.vec ⟨_,h⟩) := by decide +kernel
theorem move6 : ∀ e,(h : D.target 6 e<K) → checked true e (D.vec 6) (D.vec ⟨_,h⟩) := by decide +kernel
theorem move7 : ∀ e,(h : D.target 7 e<K) → checked true e (D.vec 7) (D.vec ⟨_,h⟩) := by decide +kernel
end
end SquareHex.MixedMoves.E01MaterialDictionary
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move0
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move1
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move2
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move3
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move4
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move5
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move6
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move7
