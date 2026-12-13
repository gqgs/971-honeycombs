import NativePathVertexAction
namespace SquareHex.MixedMoves.Canonical.ConvexRegions
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites
open FreeInventory.Variable.Polygon SquareHex.NativeWall SquareHex.NativeBelt SquareHex.NativeSites.Physical
noncomputable section
theorem geometric_hull_iff {S : Set Point} (small : S.Finite) (v : Point) :
    v∈hull S ↔ flat v∈convexHull ℝ (flat '' S) := by
  constructor
  · intro mem
    by_contra outside
    obtain ⟨L,b,sup,strict⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
      (small.image flat).isCompact_convexHull.isClosed outside
    let e1 : Triple := (1,0,0)
    let e2 : Triple := (0,1,0)
    let e3 : Triple := (0,0,1)
    let row := four (L e1) (L e2) (L e3) (-b)
    have id (z : Triple) : affineRow row z=L z-b := by
      have e : z=z.1 • e1+z.2.1 • e2+z.2.2 • e3 := by ext <;> simp [e1,e2,e3]
      have en := congrArg L e
      simp only [map_add,map_smul,smul_eq_mul] at en
      dsimp [affineRow,row,four]; linarith only [en]
    have test := (hull_by_value S v).mp mem row (fun w hw => by
      have le := (sup _ (subset_convexHull ℝ _ (mem_image_of_mem flat hw))).le
      have e := id (flat w); rw [row_at] at e
      exact nonpos_of_mul_nonpos_left (e.symm ▸ sub_nonpos.mpr le) (radius_pos _))
    have e := id (flat v); rw [row_at] at e
    linarith only [strict,e,mul_nonpos_of_nonpos_of_nonneg test (radius_pos v).le]
  · intro inside
    apply (hull_by_value S v).mpr
    intro l all
    have sub : flat '' S ⊆ (affineRow l) ⁻¹' Iic 0 := by
      rintro _ ⟨w,hw,rfl⟩
      change affineRow l (flat w) ≤ 0
      rw [row_at]
      exact mul_nonpos_of_nonpos_of_nonneg (all _ hw) (radius_pos _).le
    have le : affineRow l (flat v) ≤ 0 :=
      convexHull_min sub ((convex_Iic (0:ℝ)).affine_preimage _) inside
    rw [row_at] at le
    exact nonpos_of_mul_nonpos_left le (radius_pos _)

end
end SquareHex.MixedMoves.Canonical.ConvexRegions
namespace SquareHex.MixedMoves.Marked.NativeWalls.E01
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites SquareHex.NativeSites.Physical
open FreeInventory.Variable.Polygon Canonical SquareHex.NativeWall SquareHex.NativeBelt
theorem physical_tiling_iff_faces (i : Fin 14) :
    PhysicalTiling (length true) (bodiesAt i) ↔
      (∀ x l,FacetPlane (bodiesAt i x) l → ∃ f,even f ∧ ChordFace f (length true) (sectionOn (bodiesAt i x) l)) ∧
      (∀ x y,bodiesAt i x≠bodiesAt i y → IsExtreme ℝ (bodiesAt i x) (bodiesAt i x∩bodiesAt i y)) := by
  rw [physical_tiling_iff]
  exact ⟨fun h=>⟨h.1,h.2.1⟩,fun h=>⟨h.1,h.2,fun _ _=>literal_vertex_transitive i⟩⟩
end SquareHex.MixedMoves.Marked.NativeWalls.E01
