import E01MaterialsData
namespace SquareHex.MixedMoves.E01MaterialDictionary
open Marked.NativeWalls.MaterialCloud Canonical.ConvexRegions.ReturnCodes
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem move88 : ∀ e,(h : D.target 88 e<K) → checked true e (D.vec 88) (D.vec ⟨_,h⟩) := by decide +kernel
theorem move89 : ∀ e,(h : D.target 89 e<K) → checked true e (D.vec 89) (D.vec ⟨_,h⟩) := by decide +kernel
end
end SquareHex.MixedMoves.E01MaterialDictionary
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move88
#print axioms SquareHex.MixedMoves.E01MaterialDictionary.move89
