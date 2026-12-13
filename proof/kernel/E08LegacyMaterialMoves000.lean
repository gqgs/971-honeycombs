import E08LegacyMaterialData
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.LegacyMaterial
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
open Canonical.ConvexRegions.ReturnCodes
theorem mv0 : ∀ e,(h : D.target 0 e<K) → checked true e (D.vec 0) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv1 : ∀ e,(h : D.target 1 e<K) → checked true e (D.vec 1) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv2 : ∀ e,(h : D.target 2 e<K) → checked true e (D.vec 2) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv3 : ∀ e,(h : D.target 3 e<K) → checked true e (D.vec 3) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv4 : ∀ e,(h : D.target 4 e<K) → checked true e (D.vec 4) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv5 : ∀ e,(h : D.target 5 e<K) → checked true e (D.vec 5) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv6 : ∀ e,(h : D.target 6 e<K) → checked true e (D.vec 6) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv7 : ∀ e,(h : D.target 7 e<K) → checked true e (D.vec 7) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv8 : ∀ e,(h : D.target 8 e<K) → checked true e (D.vec 8) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv9 : ∀ e,(h : D.target 9 e<K) → checked true e (D.vec 9) (D.vec ⟨_,h⟩) := by decide +kernel
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.LegacyMaterial
