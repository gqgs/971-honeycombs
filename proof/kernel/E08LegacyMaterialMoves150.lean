import E08LegacyMaterialData
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.LegacyMaterial
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
open Canonical.ConvexRegions.ReturnCodes
theorem mv150 : ∀ e,(h : D.target 150 e<K) → checked true e (D.vec 150) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv151 : ∀ e,(h : D.target 151 e<K) → checked true e (D.vec 151) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv152 : ∀ e,(h : D.target 152 e<K) → checked true e (D.vec 152) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv153 : ∀ e,(h : D.target 153 e<K) → checked true e (D.vec 153) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv154 : ∀ e,(h : D.target 154 e<K) → checked true e (D.vec 154) (D.vec ⟨_,h⟩) := by decide +kernel
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.LegacyMaterial
