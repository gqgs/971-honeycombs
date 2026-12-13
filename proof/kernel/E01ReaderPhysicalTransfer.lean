import E01ZeroReaderRows

namespace SquareHex.MixedMoves.Canonical
open Set Census.Geometry SquareHex.NativeSites.Physical
noncomputable section

theorem PhysicalTiling.of_range {I J : Type*} {B : I → Set Triple} {D : J → Set Triple}
    {q : ℝ} (X : PhysicalTiling q B) (eq : range B = range D) : PhysicalTiling q D := by
  have src (j : J) : ∃ i, B i = D j := by
    change D j ∈ range B; rw [eq]; exact mem_range_self j
  have dst (i : I) : ∃ j, D j = B i := by
    change B i ∈ range D; rw [←eq]; exact mem_range_self i
  have fam : bodyFamily B = bodyFamily D := by
    ext A
    constructor
    · rintro ⟨i,rfl⟩; obtain ⟨j,e⟩ := dst i; exact ⟨j,congrArg _ e⟩
    · rintro ⟨j,rfl⟩; obtain ⟨i,e⟩ := src j; exact ⟨i,congrArg _ e⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro j; obtain ⟨i,h⟩ := src j; exact h ▸ X.cells i
  · intro p; obtain ⟨i,hp⟩ := X.cover p; obtain ⟨j,h⟩ := dst i; exact ⟨j,h.symm ▸ hp⟩
  · intro K c h; rw [←eq]; exact X.locallyFinite K c h
  · intro j k ne
    obtain ⟨a,h⟩ := src j; obtain ⟨b,e⟩ := src k
    rw [←h,←e] at ne ⊢; exact X.faces a b ne
  · intro j k ne
    obtain ⟨a,h⟩ := src j; obtain ⟨b,e⟩ := src k
    rw [←h,←e] at ne ⊢; exact X.interiors a b ne
  · intro p z hp hz
    have pull {t : Point} (atD : ∃ j, flat t ∈ (D j).extremePoints ℝ) : ∃ i,flat t ∈ (B i).extremePoints ℝ := by
      obtain ⟨j,h⟩ := atD; obtain ⟨i,e⟩ := src j; exact ⟨i,e.symm ▸ h⟩
    rw [←fam]; exact X.vertexTransitive p z (pull hp) (pull hz)

end
end SquareHex.MixedMoves.Canonical

namespace SquareHex.MixedMoves.Marked.NativeWalls.E01.ZeroReaderRows
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation Canonical SquareHex.KleinNearest SquareHex.NativeSites.Physical
noncomputable section

def flatBodies (i : Fin 20) (K : families i) := flat '' K.val

theorem same_flat_range (i : Fin 20) : range (flatBodies i)=range (bodiesAt 0) := by
  have e (z : Flags 0) : flat '' (flat ⁻¹' bodiesAt 0 z)=bodiesAt 0 z := by
    change flat '' (flat ⁻¹' (flat '' _))=flat '' _
    rw [flat_inj.preimage_image]
  ext B
  constructor
  · rintro ⟨K,rfl⟩
    have mem : K.val ∈ bodyFamily (bodiesAt 0) := all_twenty_equal i ▸ K.property
    obtain ⟨z,eq⟩ := mem
    exact ⟨z,by change bodiesAt 0 z=flat '' K.val;rw [←eq,e]⟩
  · rintro ⟨z,rfl⟩
    refine ⟨⟨flat ⁻¹' bodiesAt 0 z,?_⟩,e z⟩
    rw [all_twenty_equal]
    exact mem_range_self (f:=fun x : Flags 0 => flat ⁻¹' bodiesAt 0 x) z

theorem physical_tiling_transfer (i : Fin 20) :
    PhysicalTiling (length true) (flatBodies i) ↔ PhysicalTiling (length true) (bodiesAt 0) :=
  ⟨fun h=>h.of_range (same_flat_range i),fun h=>h.of_range (same_flat_range i).symm⟩

theorem convex_cells (i : Fin 20) (K : families i) : Convex ℝ (flatBodies i K) := by
  obtain ⟨x,h⟩ := same_flat_range i ▸ (mem_range_self (f:=flatBodies i) K)
  exact h ▸ literal_convex 0 x

theorem polyhedra (i : Fin 20) (K : families i) :
    (∃ H : Finset R4, halfspaceBody H = flatBodies i K) ∧ IsCompact (flatBodies i K) ∧
      flatBodies i K ⊆ ball ∧ (interior (flatBodies i K)).Nonempty ∧
      ∃ F : Set Triple, F.Finite ∧ convexHull ℝ F = flatBodies i K := by
  obtain ⟨x,h⟩ := same_flat_range i ▸ (mem_range_self (f:=flatBodies i) K)
  exact h ▸ actual_polyhedra 0 x

theorem packing (i : Fin 20) :
    (∀ p : Point, ∃ K, flat p ∈ flatBodies i K) ∧
    (∀ D : Set Triple, IsCompact D → D ⊆ ball →
      {U : Set Triple | U ∈ range (flatBodies i) ∧ (U ∩ D).Nonempty}.Finite) ∧
    ∀ K L, flatBodies i K ≠ flatBodies i L →
      Disjoint (interior (flatBodies i K)) (interior (flatBodies i L)) := by
  obtain ⟨cover,loc,inter⟩ := packing_geometry 0
  refine ⟨?_,?_,?_⟩
  · intro p
    obtain ⟨x,hp⟩ := cover p
    have mem : bodiesAt 0 x ∈ range (flatBodies i) := (same_flat_range i).symm ▸ mem_range_self x
    obtain ⟨K,h⟩ := mem
    exact ⟨K,h.symm ▸ hp⟩
  · intro D c d; rw [same_flat_range]; exact loc D c d
  · intro K L ne
    obtain ⟨x,h⟩ := same_flat_range i ▸ (mem_range_self (f:=flatBodies i) K)
    obtain ⟨y,e⟩ := same_flat_range i ▸ (mem_range_self (f:=flatBodies i) L)
    rw [←h,←e] at ne ⊢
    exact inter x y ne

end
end SquareHex.MixedMoves.Marked.NativeWalls.E01.ZeroReaderRows
#print axioms SquareHex.MixedMoves.Canonical.PhysicalTiling.of_range
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E01.ZeroReaderRows.same_flat_range
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E01.ZeroReaderRows.physical_tiling_transfer
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E01.ZeroReaderRows.convex_cells
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E01.ZeroReaderRows.polyhedra
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E01.ZeroReaderRows.packing
