import E01JoinedPolygonMetric
import E01JoinedExterior
import E01JoinedFacetPrelude

namespace SquareHex.MixedMoves.Marked.NativeWalls.Prototypes
open Set Real Census Census.Projective Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites
open FreeInventory.Klein FreeInventory.Variable FreeInventory.Variable.Polygon KleinFans Template Internal Canonical
open SquareHex.RootCodes SquareHex.NativeSites.Physical SquareHex.NativeWall MaterialCloud
set_option autoImplicit false
set_option maxHeartbeats 220000
noncomputable section
variable {S : Type*} {b : Bool} {T : Table S} {s : S} {ok : Valid b T}
private theorem corner_height (x : FlagLabel T s ok) (p : ModelIndex (shape (T.tag x.val.1))) :
    (atLabel x).form 3 (unitLift (siteAt x p))=(baryCoeffs (T.tag x.val.1) p.val 3:ℝ) := by
  rw [siteAt,←motion_lift,Carriers.site_lift_coordinates]
  change Panels.wall b (T.tag x.val.1) 3 ((linearPlacement x.val.2).symm (linearPlacement _ _))=_
  rw [LinearEquiv.symm_apply_apply,Panels.evaluate]
  have n : ∀ t i : I4,Panels.normals t 3 i=if i=3 then 1 else 0 := by decide
  simp [n]

theorem slot_fixed (t : I4) (i : Fin (N t)) : slot t i.val=i := by
  apply Fin.ext
  have lt : ((i.val:ℕ):ℤ)<(N t:ℤ) := by exact_mod_cast i.isLt
  change (((i.val:ℤ)%(N t:ℤ)).toNat)=i.val
  rw [Int.emod_eq_of_lt (by positivity) lt];rfl

theorem vertex_hull (x : FlagLabel T s ok) :
    (flat '' modeledBody x)∩heldPlane x=convexHull ℝ (flat '' range (fun j : Fin (N (T.tag x.val.1))=>vertex x j.val)) := by
  let t:=T.tag x.val.1
  let f:=((atLabel x).form 3).toAffineMap.comp sectionMap
  let S₀ := range (fun j : Fin (N t)=>vertex x j.val)
  have site_sub (p : Point) (hp : p∈modeledSites x) : p∈modeledBody x := subset_convexHull ℝ _ (mem_image_of_mem flat hp)
  have nonneg : ∀ v∈flat '' modeledSites x,0≤f v := by
    rintro _ ⟨p,hp,rfl⟩;exact supports_model x (site_sub p hp)
  have spec (v : ModelIndex (shape t)) : flat (siteAt x v)∈heldPlane x ↔ baryCoeffs t v.val 3=0 := by
    change (atLabel x).form 3 (sectionMap (flat (siteAt x v)))=0 ↔ _
    rw [section_at,map_smul,smul_eq_mul,mul_eq_zero,corner_height]
    simp [(radius_pos (siteAt x v)).ne',t]
  have cutSites : (flat '' modeledSites x)∩heldPlane x=flat '' S₀ := by
    ext z
    constructor
    · rintro ⟨⟨_,⟨_,⟨v,rfl⟩,rfl⟩,rfl⟩,on⟩
      obtain ⟨i,rfl⟩:=(on_plane t v).mp ((spec v).mp on)
      refine ⟨_,⟨i,rfl⟩,?_⟩
      change flat (siteAt x (idx t (slot t i.val)))=flat (siteAt x (idx t i))
      rw [slot_fixed t i]
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      change flat (siteAt x (idx t (slot t i.val)))∈_
      rw [slot_fixed t i]
      exact ⟨⟨_,⟨_,⟨_,rfl⟩,rfl⟩,rfl⟩,(spec _).mpr ((on_plane ..).mpr ⟨i,rfl⟩)⟩
  have poly : (flat '' modeledBody x)∩heldPlane x=convexHull ℝ (flat '' S₀) := by
    rw [modeledBody,flat_hull,←cutSites]
    exact SquareHex.Patch.zero_face (flat '' modeledSites x) f nonneg
  exact poly

theorem polygon (x : FlagLabel T s ok) : ChordFace (kind (T.tag x.val.1)) (length b)
    (flat ⁻¹' ((flat '' modeledBody x)∩heldPlane x)) := by
  let t:=T.tag x.val.1
  refine ⟨vertex x,?_,?_,metric x⟩
  · intro i;unfold vertex;congr 2
    apply Fin.ext
    change (((i+(N t:ℤ))%(N t:ℤ)).toNat)=(i%(N t:ℤ)).toNat
    rw [Int.add_emod_right]
  · rw [vertex_hull];ext v;exact ConvexRegions.geometric_hull_iff (finite_range _) v

end
end SquareHex.MixedMoves.Marked.NativeWalls.Prototypes

namespace SquareHex.MixedMoves.Marked.NativeWalls.E01
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites SquareHex.NativeSites.Physical SquareHex.NativeWall
open FreeInventory.Variable FreeInventory.Variable.Polygon KleinFans Template Internal Canonical SquareHex.NativeBelt
set_option autoImplicit false
noncomputable section
theorem all_facets_regular (i : Fin 14) (x : Flags i) {l : R4} (fac : FacetPlane (bodiesAt i x) l) :
    ∃ f,even f ∧ ChordFace f (length true) (sectionOn (bodiesAt i x) l) := by
  obtain ⟨y,_,eq⟩:=every_supporting_facet i x fac
  refine ⟨Prototypes.kind ((presentations i).table.tag y.val.1),?_,?_⟩
  · unfold Prototypes.kind;split <;> simp [even]
  · have section_eq : sectionOn (bodiesAt i x) l=flat ⁻¹' ((flat '' modeledBody y)∩MaterialCloud.heldPlane y) :=
      congrArg (fun U : Set Triple=>flat ⁻¹' U) eq
    rw [section_eq];exact Prototypes.polygon y

theorem physical_cells (i : Fin 14) (x : Flags i) : PhysicalCell (length true) (bodiesAt i x) := by
  obtain ⟨hs,compact,ball,full,_⟩:=actual_polyhedra i x
  exact ⟨hs,compact,ball,full,fun _=>all_facets_regular i x⟩

theorem physical_tiling_iff_intersections (i : Fin 14) :
    PhysicalTiling (length true) (bodiesAt i) ↔
    ∀ x y,bodiesAt i x≠bodiesAt i y → IsExtreme ℝ (bodiesAt i x) (bodiesAt i x∩bodiesAt i y) := by
  rw [physical_tiling_iff_faces]
  exact ⟨And.right,fun h=>⟨fun x _=>all_facets_regular i x,h⟩⟩
end
end SquareHex.MixedMoves.Marked.NativeWalls.E01
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.Prototypes.vertex_hull
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.Prototypes.polygon
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E01.all_facets_regular
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E01.physical_cells
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E01.physical_tiling_iff_intersections
