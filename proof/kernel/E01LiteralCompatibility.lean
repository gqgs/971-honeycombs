import E01DevelopedPhysicalGeometry
import E01ManuscriptTransport

namespace SquareHex.MixedMoves.Marked.NativeWalls.E01
open Set Census.Geometry SquareHex.MixedMoves.Canonical
open SquareHex.KleinNearest SquareHex.E01Mass.Centered.Seams.Packed.Numeric

set_option maxRecDepth 65536
set_option maxHeartbeats 0

/-- Test against the original concrete presentation, including its dependent flags. -/
theorem literal_body_eq (w : Fin 14) (x : Flags w) :
    bodiesAt w x = flat '' ((representation.motion x.val.2).toEquiv ''
      SquareHex.E01Mass.Centered.Seams.reachedUnion w x.val.1) := by
  fin_cases w
  · exact original_region_eq 0 x
  · exact original_region_eq 1 x
  · exact original_region_eq 2 x
  · exact original_region_eq 3 x
  · exact original_region_eq 4 x
  · exact original_region_eq 5 x
  · exact original_region_eq 6 x
  · exact original_region_eq 7 x
  · exact original_region_eq 8 x
  · exact original_region_eq 9 x
  · exact original_region_eq 10 x
  · exact original_region_eq 11 x
  · exact original_region_eq 12 x
  · exact original_region_eq 13 x

theorem literal_family_eq (w : Fin 14) :
    range (fun x : Flags w => flat ⁻¹' bodiesAt w x) = archiveFamily w := by
  fin_cases w <;> rfl

theorem literal_congruent_iff (i j : Fin 14) :
    (∃ g : GroupOfMotions, push g (bodyFamily (bodiesAt i)) = bodyFamily (bodiesAt j)) ↔
      SquareHex.E01Mass.Centered.Seams.Language.label i = SquareHex.E01Mass.Centered.Seams.Language.label j := by
  unfold bodyFamily
  rw [literal_family_eq, literal_family_eq]
  exact manuscript_congruent_iff i j

open SquareHex.E01Mass.Centered.Seams

theorem presentations_unique (P : Fin 14 → Presentation)
    (table : ∀ i, (P i).table = batch i) (word : ∀ i, (P i).word = originalWord i)
    (model : ∀ i, (P i).model = labels i) : P = presentations := by
  funext i
  apply Presentation.eq_of_data
  · exact (table i).trans (by fin_cases i <;> rfl)
  · exact (word i).trans (by fin_cases i <;> rfl)
  · exact (model i).trans (by fin_cases i <;> rfl)

theorem literal_convex (i : Fin 14) (x : Flags i) : Convex ℝ (bodiesAt i x) :=
  convex_group (presentations i).packets (presentations i).symmetric (presentations i).supports x

theorem literal_transporter (i j : Fin 14) (x : OldFlag i 0) (g : GroupOfMotions) :
    push g (bodyFamily (bodiesAt i)) = bodyFamily (bodiesAt j) ↔
      ∃ y : OldFlag j 0, g.val = (representation.motion (rootMotion x y)).toEquiv ∧
        ∃ pairs, shortChecks (rowTable i) (rowTable j) (ownerBit i) (ownerBit j)
          x.val.1 y.val.1 pairs := by
  have bridge (w : Fin 14) : bodyFamily (bodiesAt w) = bodyFamily (batchBodiesAt w) :=
    literal_family_eq w
  rw [bridge, bridge]
  exact manuscript_transporter i j x g

def literalSetoid : Setoid (Fin 14) where
  r i j := ∃ g : GroupOfMotions, push g (bodyFamily (bodiesAt i)) = bodyFamily (bodiesAt j)
  iseqv := ⟨fun i => (literal_congruent_iff i i).mpr rfl,
    fun h => (literal_congruent_iff ..).mpr ((literal_congruent_iff ..).mp h).symm,
    fun h k => (literal_congruent_iff ..).mpr (((literal_congruent_iff ..).mp h).trans ((literal_congruent_iff ..).mp k))⟩

theorem four_literal_classes : Nat.card (Quotient literalSetoid) = 4 := by
  have eq : literalSetoid = archiveSetoid := by
    ext i j
    exact (literal_congruent_iff i j).trans ((archive_iff i j).trans (native_iff_label i j)).symm
  rw [eq]
  exact four_original_native_classes

end SquareHex.MixedMoves.Marked.NativeWalls.E01
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E01.literal_body_eq
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E01.literal_family_eq
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E01.literal_congruent_iff
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E01.presentations_unique
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E01.literal_convex
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E01.literal_transporter
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E01.four_literal_classes
