import E01MaterialsData
namespace SquareHex.MixedMoves.E01MaterialDictionary
open Marked.NativeWalls.MaterialCloud Canonical.ConvexRegions.ReturnCodes
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem move32 : ∀ e,(h : D.target 32 e<K) → checked true e (D.vec 32) (D.vec ⟨_,h⟩) := by decide +kernel
theorem move33 : ∀ e,(h : D.target 33 e<K) → checked true e (D.vec 33) (D.vec ⟨_,h⟩) := by decide +kernel
theorem move34 : ∀ e,(h : D.target 34 e<K) → checked true e (D.vec 34) (D.vec ⟨_,h⟩) := by decide +kernel
theorem move35 : ∀ e,(h : D.target 35 e<K) → checked true e (D.vec 35) (D.vec ⟨_,h⟩) := by decide +kernel
theorem move36 : ∀ e,(h : D.target 36 e<K) → checked true e (D.vec 36) (D.vec ⟨_,h⟩) := by decide +kernel
theorem move37 : ∀ e,(h : D.target 37 e<K) → checked true e (D.vec 37) (D.vec ⟨_,h⟩) := by decide +kernel
theorem move38 : ∀ e,(h : D.target 38 e<K) → checked true e (D.vec 38) (D.vec ⟨_,h⟩) := by decide +kernel
theorem move39 : ∀ e,(h : D.target 39 e<K) → checked true e (D.vec 39) (D.vec ⟨_,h⟩) := by decide +kernel
end
end SquareHex.MixedMoves.E01MaterialDictionary
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move32
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move33
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move34
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move35
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move36
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move37
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move38
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move39
