import E04WordFourData
namespace SquareHex.MixedMoves.Marked.NativeWalls.E04.WordFour
open Set Census Census.Geometry KleinFans Template Internal Canonical MaterialCloud
open Canonical.ConvexRegions.ReturnCodes
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem mv90 : ∀ e,(h : D.target 90 e<K) → checked true e (D.vec 90) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv91 : ∀ e,(h : D.target 91 e<K) → checked true e (D.vec 91) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv92 : ∀ e,(h : D.target 92 e<K) → checked true e (D.vec 92) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv93 : ∀ e,(h : D.target 93 e<K) → checked true e (D.vec 93) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv94 : ∀ e,(h : D.target 94 e<K) → checked true e (D.vec 94) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv95 : ∀ e,(h : D.target 95 e<K) → checked true e (D.vec 95) (D.vec ⟨_,h⟩) := by decide +kernel
end
end SquareHex.MixedMoves.Marked.NativeWalls.E04.WordFour
