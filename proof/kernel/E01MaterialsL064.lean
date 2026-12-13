import E01MaterialsData
namespace SquareHex.MixedMoves.E01MaterialDictionary
open Marked.NativeWalls.MaterialCloud Canonical.ConvexRegions.ReturnCodes
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem move64 : ∀ e,(h : D.target 64 e<K) → checked true e (D.vec 64) (D.vec ⟨_,h⟩) := by decide +kernel
theorem move65 : ∀ e,(h : D.target 65 e<K) → checked true e (D.vec 65) (D.vec ⟨_,h⟩) := by decide +kernel
theorem move66 : ∀ e,(h : D.target 66 e<K) → checked true e (D.vec 66) (D.vec ⟨_,h⟩) := by decide +kernel
theorem move67 : ∀ e,(h : D.target 67 e<K) → checked true e (D.vec 67) (D.vec ⟨_,h⟩) := by decide +kernel
theorem move68 : ∀ e,(h : D.target 68 e<K) → checked true e (D.vec 68) (D.vec ⟨_,h⟩) := by decide +kernel
theorem move69 : ∀ e,(h : D.target 69 e<K) → checked true e (D.vec 69) (D.vec ⟨_,h⟩) := by decide +kernel
theorem move70 : ∀ e,(h : D.target 70 e<K) → checked true e (D.vec 70) (D.vec ⟨_,h⟩) := by decide +kernel
theorem move71 : ∀ e,(h : D.target 71 e<K) → checked true e (D.vec 71) (D.vec ⟨_,h⟩) := by decide +kernel
end
end SquareHex.MixedMoves.E01MaterialDictionary
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move64
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move65
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move66
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move67
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move68
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move69
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move70
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move71
