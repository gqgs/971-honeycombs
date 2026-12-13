import E04WordFourData
namespace SquareHex.MixedMoves.Marked.NativeWalls.E04.WordFour
open Set Census Census.Geometry KleinFans Template Internal Canonical MaterialCloud
open Canonical.ConvexRegions.ReturnCodes
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem mv120 : ∀ e,(h : D.target 120 e<K) → checked true e (D.vec 120) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv121 : ∀ e,(h : D.target 121 e<K) → checked true e (D.vec 121) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv122 : ∀ e,(h : D.target 122 e<K) → checked true e (D.vec 122) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv123 : ∀ e,(h : D.target 123 e<K) → checked true e (D.vec 123) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv124 : ∀ e,(h : D.target 124 e<K) → checked true e (D.vec 124) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv125 : ∀ e,(h : D.target 125 e<K) → checked true e (D.vec 125) (D.vec ⟨_,h⟩) := by decide +kernel
end
end SquareHex.MixedMoves.Marked.NativeWalls.E04.WordFour
