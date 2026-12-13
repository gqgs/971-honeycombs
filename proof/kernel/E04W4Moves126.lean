import E04WordFourData
namespace SquareHex.MixedMoves.Marked.NativeWalls.E04.WordFour
open Set Census Census.Geometry KleinFans Template Internal Canonical MaterialCloud
open Canonical.ConvexRegions.ReturnCodes
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem mv126 : ∀ e,(h : D.target 126 e<K) → checked true e (D.vec 126) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv127 : ∀ e,(h : D.target 127 e<K) → checked true e (D.vec 127) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv128 : ∀ e,(h : D.target 128 e<K) → checked true e (D.vec 128) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv129 : ∀ e,(h : D.target 129 e<K) → checked true e (D.vec 129) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv130 : ∀ e,(h : D.target 130 e<K) → checked true e (D.vec 130) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv131 : ∀ e,(h : D.target 131 e<K) → checked true e (D.vec 131) (D.vec ⟨_,h⟩) := by decide +kernel
end
end SquareHex.MixedMoves.Marked.NativeWalls.E04.WordFour
