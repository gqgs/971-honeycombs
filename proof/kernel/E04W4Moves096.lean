import E04WordFourData
namespace SquareHex.MixedMoves.Marked.NativeWalls.E04.WordFour
open Set Census Census.Geometry KleinFans Template Internal Canonical MaterialCloud
open Canonical.ConvexRegions.ReturnCodes
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem mv96 : ∀ e,(h : D.target 96 e<K) → checked true e (D.vec 96) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv97 : ∀ e,(h : D.target 97 e<K) → checked true e (D.vec 97) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv98 : ∀ e,(h : D.target 98 e<K) → checked true e (D.vec 98) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv99 : ∀ e,(h : D.target 99 e<K) → checked true e (D.vec 99) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv100 : ∀ e,(h : D.target 100 e<K) → checked true e (D.vec 100) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv101 : ∀ e,(h : D.target 101 e<K) → checked true e (D.vec 101) (D.vec ⟨_,h⟩) := by decide +kernel
end
end SquareHex.MixedMoves.Marked.NativeWalls.E04.WordFour
