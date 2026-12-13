import E04WordFourData
namespace SquareHex.MixedMoves.Marked.NativeWalls.E04.WordFour
open Set Census Census.Geometry KleinFans Template Internal Canonical MaterialCloud
open Canonical.ConvexRegions.ReturnCodes
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem mv42 : ∀ e,(h : D.target 42 e<K) → checked true e (D.vec 42) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv43 : ∀ e,(h : D.target 43 e<K) → checked true e (D.vec 43) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv44 : ∀ e,(h : D.target 44 e<K) → checked true e (D.vec 44) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv45 : ∀ e,(h : D.target 45 e<K) → checked true e (D.vec 45) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv46 : ∀ e,(h : D.target 46 e<K) → checked true e (D.vec 46) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv47 : ∀ e,(h : D.target 47 e<K) → checked true e (D.vec 47) (D.vec ⟨_,h⟩) := by decide +kernel
end
end SquareHex.MixedMoves.Marked.NativeWalls.E04.WordFour
