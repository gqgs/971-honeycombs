import MixedPhysicalTilingRegistration
import NativeDevelopedConvexBody
import E01OriginalNativeCount

namespace SquareHex.E01Mass.Centered.Seams.Packed.Numeric
open Set Census.Geometry SquareHex.MixedMoves SquareHex.MixedMoves.Canonical
open SquareHex.MixedMoves.Marked SquareHex.MixedMoves.Internal

/-- The actual body-family convention used by the manuscript's PhysicalTiling
predicate, specialized to the old numerical row and facet-word expression. -/
theorem manuscript_family (w : Fin 14) :
    bodyFamily (batchBodiesAt w) = nativeFamily w 0 := archive_family_eq w

/-- Reuse the original legacy convexity theorem and its measured side supports
on the actual batch row, validity proof and least-flag facet word. -/
theorem original_batch_convex (w : Fin 14) (x : OriginalFlag w) :
    Convex ℝ (batchBodiesAt w x) := by
  have bind {T : Table (Fin 44)} (ok : Valid true T) {m : Fin 44 → Bool}
      (tab : T = rowTable w) (bits : m = ownerBit w) (z : FlagLabel T 0 ok) :
      Convex ℝ (flat '' groupedBody m z) := by
    subst T
    subst m
    exact NativeWalls.convex_group (row_packets w) (row_symmetric w) (row_supports w 0) z
  exact bind (batchValid w) ((actual_table w).trans (data_binding w).1.symm)
    ((actual_erasure w).trans (data_binding w).2.symm) x

/-- One specified motion on the unmarked physical family is tested by a
target flag, its measured placement, and a finite relation on the two
44-state tables. This retains the actual motion, including for stabilizers. -/
theorem manuscript_transporter (w v : Fin 14) (x : OldFlag w 0) (g : GroupOfMotions) :
    push g (bodyFamily (batchBodiesAt w)) = bodyFamily (batchBodiesAt v) ↔
      ∃ y : OldFlag v 0, g.val = (representation.motion (rootMotion x y)).toEquiv ∧
        ∃ pairs, shortChecks (rowTable w) (rowTable v) (ownerBit w) (ownerBit v)
          x.val.1 y.val.1 pairs := by
  rw [manuscript_family, manuscript_family]
  constructor
  · intro moves
    let f := representation.motion g
    have pair := (all_native_transporters w v 0 0 f).mp moves
    let F := recoverCloud f (row_packets w) (row_packets v) (cloud_of_bodies f pair.1)
    have bits (z : OldFlag w 0) : ownerBit w z.val.1 = ownerBit v (F.labels z).val.1 := by
      have common := F.common (ownerBit w) (ownerBit v) pair.2 z ((registered true (rowTable w) 0 (row_valid w)).cross z 3)
      rw [F.crosses] at common
      exact Bool.eq_iff_iff.mpr ((bit_iff_common (row_packets w) _ (row_symmetric w) (row_supports w 0) z).trans
        (common.trans (bit_iff_common (row_packets v) _ (row_symmetric v) (row_supports v 0) (F.labels z)).symm))
    exact ⟨F.labels x, pins_placement F x, F.short _ _ bits x⟩
  · rintro ⟨y, pose, pairs, good⟩
    obtain ⟨F, _, bits⟩ := realize_short (row_packets w) (row_packets v) (ownerBit w) (ownerBit v) x y good
    change (fun B : Set Point => g.val '' B) '' nativeFamily w 0 = nativeFamily v 0
    rw [pose]
    exact F.groups _ _ bits

theorem manuscript_congruent_iff (w v : Fin 14) :
    (∃ g : GroupOfMotions, push g (bodyFamily (batchBodiesAt w)) = bodyFamily (batchBodiesAt v)) ↔
      Language.label w = Language.label v := by
  rw [← native_iff_label]
  constructor
  · rintro ⟨g, h⟩
    rw [manuscript_family, manuscript_family] at h
    exact ⟨representation.motion g, h⟩
  · rintro ⟨f, h⟩
    refine ⟨⟨f.toEquiv, f.metric⟩, ?_⟩
    rw [manuscript_family, manuscript_family]
    exact h

end SquareHex.E01Mass.Centered.Seams.Packed.Numeric
#print axioms SquareHex.E01Mass.Centered.Seams.Packed.Numeric.manuscript_family
#print axioms SquareHex.E01Mass.Centered.Seams.Packed.Numeric.original_batch_convex
#print axioms SquareHex.E01Mass.Centered.Seams.Packed.Numeric.manuscript_transporter
#print axioms SquareHex.E01Mass.Centered.Seams.Packed.Numeric.manuscript_congruent_iff
