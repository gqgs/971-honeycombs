import NativeCanonicalCells

/-! Ambient hyperbolic isometries preserve affine betweenness and convex
faces on Klein images. They need not be affine in the Klein coordinates. -/
namespace SquareHex.NativeSites
open Set Census Census.Geometry Census.Geometry.Orientation
open FreeInventory.Variable.Polygon SquareHex.NativeWall
noncomputable section

theorem move_segment (g : Motion) (u v p : Point) :
    flat p∈segment ℝ (flat u) (flat v) ↔
    flat (g.toEquiv p)∈segment ℝ (flat (g.toEquiv u)) (flat (g.toEquiv v)) := by
  simpa only [image_insert_eq,image_singleton,convexHull_pair] using
    finite_hull_motion g (Set.toFinite ({u,v}:Set Point)) p

theorem move_openSegment (g : Motion) (u v p : Point) :
    flat p∈openSegment ℝ (flat u) (flat v) ↔
    flat (g.toEquiv p)∈openSegment ℝ (flat (g.toEquiv u)) (flat (g.toEquiv v)) := by
  by_cases left : u=p
  · subst u; simp only [left_mem_openSegment_iff,flat_inj.eq_iff,g.toEquiv.injective.eq_iff]
  by_cases right : v=p
  · subst v; simp only [right_mem_openSegment_iff,flat_inj.eq_iff,g.toEquiv.injective.eq_iff]
  have ls : flat u≠flat p := fun h=>left (flat_inj h)
  have rs : flat v≠flat p := fun h=>right (flat_inj h)
  have lt : flat (g.toEquiv u)≠flat (g.toEquiv p) := fun h=>left (g.toEquiv.injective (flat_inj h))
  have rt : flat (g.toEquiv v)≠flat (g.toEquiv p) := fun h=>right (g.toEquiv.injective (flat_inj h))
  exact ⟨fun h=>mem_openSegment_of_ne_left_right lt rt ((move_segment ..).mp (openSegment_subset_segment _ _ _ h)),
    fun h=>mem_openSegment_of_ne_left_right ls rs ((move_segment ..).mpr (openSegment_subset_segment _ _ _ h))⟩

theorem motion_face (g : Motion) {A F : Set Point} (h : IsExtreme ℝ (flat '' A) (flat '' F)) :
    IsExtreme ℝ (flat '' (g.toEquiv '' A)) (flat '' (g.toEquiv '' F)) := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    obtain ⟨q,hq,e⟩ := h.subset (mem_image_of_mem flat hp)
    exact ⟨_,⟨p,flat_inj e ▸ hq,rfl⟩,rfl⟩
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ _ ⟨_,⟨y,hy,rfl⟩,rfl⟩ _ ⟨_,⟨z,hz,rfl⟩,rfl⟩ seg
    have hit := h.left_mem_of_mem_openSegment (mem_image_of_mem flat hx) (mem_image_of_mem flat hy)
      (mem_image_of_mem flat hz) ((move_openSegment g x y z).mpr seg)
    obtain ⟨q,hq,e⟩ := hit
    exact ⟨_,⟨x,flat_inj e ▸ hq,rfl⟩,rfl⟩

theorem move_extreme_vertex (g : Motion) {A : Set Point} {p : Point} (h : flat p∈(flat '' A).extremePoints ℝ) :
    flat (g.toEquiv p)∈(flat '' (g.toEquiv '' A)).extremePoints ℝ := by
  have f : IsExtreme ℝ (flat '' A) (flat '' {p}) := by simpa only [image_singleton,isExtreme_singleton] using h
  simpa only [image_singleton,isExtreme_singleton] using motion_face g f

end
end SquareHex.NativeSites
#print axioms SquareHex.NativeSites.move_openSegment
#print axioms SquareHex.NativeSites.motion_face
#print axioms SquareHex.NativeSites.move_extreme_vertex
