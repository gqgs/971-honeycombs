import E04WordFourData
namespace SquareHex.MixedMoves.Marked.NativeWalls.E04.WordFour
open Set Census Census.Geometry KleinFans Template Internal Canonical MaterialCloud
open Canonical.ConvexRegions.ReturnCodes
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem mv6 : ∀ e,(h : D.target 6 e<K) → checked true e (D.vec 6) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv7 : ∀ e,(h : D.target 7 e<K) → checked true e (D.vec 7) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv8 : ∀ e,(h : D.target 8 e<K) → checked true e (D.vec 8) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv9 : ∀ e,(h : D.target 9 e<K) → checked true e (D.vec 9) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv10 : ∀ e,(h : D.target 10 e<K) → checked true e (D.vec 10) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv11 : ∀ e,(h : D.target 11 e<K) → checked true e (D.vec 11) (D.vec ⟨_,h⟩) := by decide +kernel
end
end SquareHex.MixedMoves.Marked.NativeWalls.E04.WordFour
