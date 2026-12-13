import E04AtomicGeometry

namespace SquareHex.MixedMoves.Marked.NativeWalls.MaterialCloud
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites SquareHex.NativeSites.Physical
open FreeInventory.Variable FreeInventory.Variable.Polygon KleinFans Template Internal Canonical SquareHex.NativeWall SquareHex.NativeBelt
open private site_in_model material_matches facet_eval from E01JoinedFacetSections
noncomputable section
variable {S : Type*} [Fintype S] {b : Bool} {T : Table S} {s : S} {ok : Valid b T}
variable {k : Nat} {D : Book k} {P : Points S k} {m : S→Bool} {letter : S→I4→Fin 22}

theorem section_supports (pk : ∀ a r,Nonempty (Packet b T a r)) (ar : D.Correct b)
    (codes : ∀ a r,letter a r=code b T a r) (check : P.Check D T m letter) (test : SectionCheck P D b T m) :
    supportedCuts (s:=s) (ok:=ok) m := by
  apply (supported_iff_vertex_signs pk m).mpr
  rintro x off y path _ ⟨_,⟨p,rfl⟩,rfl⟩
  obtain ⟨i,hi⟩:=test.1 y.val.1 p
  obtain ⟨j,hj⟩:=capture P ar codes check path i
  have site:=hj.trans (material_matches y hi)
  change 0≤(atLabel x).form 3 (sectionMap (flat (siteAt y p)))
  rcases test.2 _ off j with ⟨den,pos⟩|⟨q,hq⟩
  · rw [section_at,map_smul,smul_eq_mul,←site,facet_eval]
    exact mul_nonneg (radius_pos _).le (div_pos (pos_sound pos) (by exact_mod_cast den)).le
  · have eq:=inject_lift ((material_matches x hq).symm.trans site)
    rw [←eq]
    exact supports_model x (site_in_model x q)

/-- A finite closed material cloud and its boundary section test certify the
complete physical tiling for a nonzero erasure, including the face-to-face condition. -/
theorem tiling_of_sections (pk : ∀ a r,Nonempty (Packet b T a r)) (ar : D.Correct b)
    (codes : ∀ a r,letter a r=code b T a r) (check : P.Check D T m letter)
    (test : SectionCheck P D b T m) (sym : erasedSymmetric (V:=T) m)
    (a : S) (routes : ∀ t, ∃ w,PathVertices.walkAway T t w=a) :
    PhysicalTiling (length b) (region (s:=s) (ok:=ok) m) := by
  have walls := section_supports (s:=s) (ok:=ok) pk ar codes check test
  have fin := finite_component (s:=s) (ok:=ok) P ar codes check
  have sections := retained_section pk P ar codes check test sym walls
  refine ⟨?_,physical_cover pk _,physical_local_finiteness pk sym,?_,physical_interiors pk sym,?_⟩
  · intro x
    obtain ⟨F,hF,eq⟩:=finite_hull pk sym walls x (fin x)
    refine ⟨finite_halfspaces pk sym walls x (fin x),eq ▸ hF.isCompact_convexHull,region_in_ball _ _,region_full _ _,?_⟩
    intro l fac
    obtain ⟨y,path,off,plane⟩:=all_facet_planes pk sym walls x (fin x) fac
    have h : region m x∩{z | affineRow l z=0}=(flat '' modeledBody y)∩heldPlane y := by
      rw [same_region pk sym path,show {z | affineRow l z=0}=heldPlane y from Set.ext plane,sections y off]
    refine ⟨Prototypes.kind (T.tag y.val.1),?_,?_⟩
    · unfold Prototypes.kind;split <;> simp [even]
    · have cut:=congrArg (fun U : Set Triple => flat ⁻¹' U) h
      change sectionOn (region m x) l=_ at cut
      rw [cut];exact Prototypes.polygon y
  · exact fun x y _ => intersections_extreme pk sym walls (fun z off=>(sections z off).le) x y
  · exact fun _ _ => PathVertices.extreme_transitive pk m a routes
end
end SquareHex.MixedMoves.Marked.NativeWalls.MaterialCloud
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.MaterialCloud.section_supports
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.MaterialCloud.tiling_of_sections
