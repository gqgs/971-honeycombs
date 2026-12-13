import E04WordFourData
namespace SquareHex.MixedMoves.Marked.NativeWalls.E04.WordFour
open Set Census Census.Geometry KleinFans Template Internal Canonical MaterialCloud
open Canonical.ConvexRegions.ReturnCodes
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem mv12 : ∀ e,(h : D.target 12 e<K) → checked true e (D.vec 12) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv13 : ∀ e,(h : D.target 13 e<K) → checked true e (D.vec 13) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv14 : ∀ e,(h : D.target 14 e<K) → checked true e (D.vec 14) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv15 : ∀ e,(h : D.target 15 e<K) → checked true e (D.vec 15) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv16 : ∀ e,(h : D.target 16 e<K) → checked true e (D.vec 16) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv17 : ∀ e,(h : D.target 17 e<K) → checked true e (D.vec 17) (D.vec ⟨_,h⟩) := by decide +kernel
end
end SquareHex.MixedMoves.Marked.NativeWalls.E04.WordFour
