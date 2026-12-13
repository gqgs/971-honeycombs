import E01LiteralCompatibility

namespace SquareHex.MixedMoves.Marked.NativeWalls.E01
open Set Census.Geometry SquareHex.KleinNearest SquareHex.E01Mass.Centered.Seams
open SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section

/-- The body in the Klein ball is exactly a placement of the retained orbit. -/
theorem literal_lift (i : Fin 14) (x : Flags i) :
    flat ⁻¹' bodiesAt i x = (representation.motion x.val.2).toEquiv '' reachedUnion i x.val.1 := by
  rw [literal_body_eq]
  exact flat_inj.preimage_image _

/-- Intrinsic nearest-site recovery on the actual unmarked body, at any placement. -/
theorem literal_recovered (i : Fin 14) (x : Flags i) :
    corners (flat ⁻¹' bodiesAt i x) =
      (representation.motion x.val.2).toEquiv '' reachedSites i x.val.1 ∧
    recovered (flat ⁻¹' bodiesAt i x) =
      (fun B : Set Point => (representation.motion x.val.2).toEquiv '' B) '' reachedAtoms i x.val.1 := by
  obtain ⟨sites,atoms⟩ := all_roots_recovered i x.val.1
  have fin : (corners (reachedUnion i x.val.1)).Finite := sites ▸ (reached_hull i x.val.1).1
  rw [literal_lift, ←corners_image, ←recovered_image _ _ fin, sites, atoms]
  exact ⟨rfl,rfl⟩

/-- Count distinct physical atoms, independent of the lift used to realize a quotient state. -/
theorem literal_multiple_iff (i : Fin 14) (x : Flags i) :
    (recovered (flat ⁻¹' bodiesAt i x)).Nontrivial ↔ (i,x.val.1) ∈ multipleRoots := by
  classical
  rw [(literal_recovered i x).2, image_nontrivial (representation.motion x.val.2).toEquiv.injective.image_injective]
  have base : body (atFlag (start i x.val.1)).vertices ∈ reachedAtoms i x.val.1 :=
    mem_range_self (f := fun y : Flag i x.val.1 => body (atFlag y).vertices) (start i x.val.1)
  simpa only [multipleRoots,Finset.mem_filter,Finset.mem_univ,true_and] using nontrivial_iff_exists_ne base

open Classical in
def literalMultipleRoots : Finset (Fin 14 × Fin 44) := Finset.univ.filter (fun p =>
  ∃ x : Flags p.1, x.val.1 = p.2 ∧ (recovered (flat ⁻¹' bodiesAt p.1 x)).Nontrivial)

theorem exactly_120_literal_multiple : literalMultipleRoots.card = 120 := by
  classical
  have same : literalMultipleRoots = multipleRoots := by
    ext ⟨i,a⟩
    simp only [literalMultipleRoots,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨x,hx,h⟩
      exact hx ▸ (literal_multiple_iff i x).mp h
    · intro h
      obtain ⟨x,hx⟩ := (presentations i).onto a
      exact ⟨x,hx,(literal_multiple_iff i x).mpr (hx.symm ▸ h)⟩
  rw [same]
  exact exactly_120_multiple

end
end SquareHex.MixedMoves.Marked.NativeWalls.E01
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E01.literal_lift
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E01.literal_recovered
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E01.literal_multiple_iff
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E01.exactly_120_literal_multiple
