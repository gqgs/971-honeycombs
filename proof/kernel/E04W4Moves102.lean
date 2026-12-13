import E04WordFourData
namespace SquareHex.MixedMoves.Marked.NativeWalls.E04.WordFour
open Set Census Census.Geometry KleinFans Template Internal Canonical MaterialCloud
open Canonical.ConvexRegions.ReturnCodes
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem mv102 : ∀ e,(h : D.target 102 e<K) → checked true e (D.vec 102) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv103 : ∀ e,(h : D.target 103 e<K) → checked true e (D.vec 103) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv104 : ∀ e,(h : D.target 104 e<K) → checked true e (D.vec 104) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv105 : ∀ e,(h : D.target 105 e<K) → checked true e (D.vec 105) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv106 : ∀ e,(h : D.target 106 e<K) → checked true e (D.vec 106) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv107 : ∀ e,(h : D.target 107 e<K) → checked true e (D.vec 107) (D.vec ⟨_,h⟩) := by decide +kernel
end
end SquareHex.MixedMoves.Marked.NativeWalls.E04.WordFour
