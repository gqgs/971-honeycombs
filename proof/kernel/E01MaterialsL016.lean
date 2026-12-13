import E01MaterialsData
namespace SquareHex.MixedMoves.E01MaterialDictionary
open Marked.NativeWalls.MaterialCloud Canonical.ConvexRegions.ReturnCodes
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem move16 : ∀ e,(h : D.target 16 e<K) → checked true e (D.vec 16) (D.vec ⟨_,h⟩) := by decide +kernel
theorem move17 : ∀ e,(h : D.target 17 e<K) → checked true e (D.vec 17) (D.vec ⟨_,h⟩) := by decide +kernel
theorem move18 : ∀ e,(h : D.target 18 e<K) → checked true e (D.vec 18) (D.vec ⟨_,h⟩) := by decide +kernel
theorem move19 : ∀ e,(h : D.target 19 e<K) → checked true e (D.vec 19) (D.vec ⟨_,h⟩) := by decide +kernel
theorem move20 : ∀ e,(h : D.target 20 e<K) → checked true e (D.vec 20) (D.vec ⟨_,h⟩) := by decide +kernel
theorem move21 : ∀ e,(h : D.target 21 e<K) → checked true e (D.vec 21) (D.vec ⟨_,h⟩) := by decide +kernel
theorem move22 : ∀ e,(h : D.target 22 e<K) → checked true e (D.vec 22) (D.vec ⟨_,h⟩) := by decide +kernel
theorem move23 : ∀ e,(h : D.target 23 e<K) → checked true e (D.vec 23) (D.vec ⟨_,h⟩) := by decide +kernel
end
end SquareHex.MixedMoves.E01MaterialDictionary
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move16
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move17
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move18
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move19
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move20
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move21
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move22
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move23
