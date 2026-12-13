import E04Word8192Data
namespace SquareHex.MixedMoves.Marked.NativeWalls.E04.Word8192
open Set Census Census.Geometry KleinFans Template Internal Canonical MaterialCloud
open Canonical.ConvexRegions.ReturnCodes
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem mv0 : ∀ e,(h : D.target 0 e<K) → checked true e (D.vec 0) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv1 : ∀ e,(h : D.target 1 e<K) → checked true e (D.vec 1) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv2 : ∀ e,(h : D.target 2 e<K) → checked true e (D.vec 2) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv3 : ∀ e,(h : D.target 3 e<K) → checked true e (D.vec 3) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv4 : ∀ e,(h : D.target 4 e<K) → checked true e (D.vec 4) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv5 : ∀ e,(h : D.target 5 e<K) → checked true e (D.vec 5) (D.vec ⟨_,h⟩) := by decide +kernel
end
end SquareHex.MixedMoves.Marked.NativeWalls.E04.Word8192
