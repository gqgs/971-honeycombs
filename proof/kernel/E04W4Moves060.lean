import E04WordFourData
namespace SquareHex.MixedMoves.Marked.NativeWalls.E04.WordFour
open Set Census Census.Geometry KleinFans Template Internal Canonical MaterialCloud
open Canonical.ConvexRegions.ReturnCodes
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem mv60 : ∀ e,(h : D.target 60 e<K) → checked true e (D.vec 60) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv61 : ∀ e,(h : D.target 61 e<K) → checked true e (D.vec 61) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv62 : ∀ e,(h : D.target 62 e<K) → checked true e (D.vec 62) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv63 : ∀ e,(h : D.target 63 e<K) → checked true e (D.vec 63) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv64 : ∀ e,(h : D.target 64 e<K) → checked true e (D.vec 64) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv65 : ∀ e,(h : D.target 65 e<K) → checked true e (D.vec 65) (D.vec ⟨_,h⟩) := by decide +kernel
end
end SquareHex.MixedMoves.Marked.NativeWalls.E04.WordFour
