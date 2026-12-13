import NativeDevelopedHalfspaces
import E01DevelopedComponents
import MixedPhysicalTilingRegistration

namespace SquareHex.MixedMoves.Marked.NativeWalls.E01
open Set Census Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites SquareHex.NativeSites.Physical
open FreeInventory.Variable.Polygon KleinFans Template Internal Canonical.Wedges.Spokes
open Canonical.ConvexRegions.EndpointMarks Canonical.ConvexRegions.EndpointMarks.LongArchive.ShapeCount
open SquareHex.MixedMoves.Canonical SquareHex.NativeBelt SquareHex.NativeWall Census.Projective
set_option autoImplicit false
noncomputable section
abbrev Flags (i : Fin 14) := FlagLabel (presentations i).table 0 (presentations i).valid
def bodiesAt (i : Fin 14) (x : Flags i) :=
  region (erased (presentations i).table (presentations i).word) x

theorem actual_polyhedra (i : Fin 14) (x : Flags i) :
    (∃ H : Finset R4,halfspaceBody H=bodiesAt i x) ∧ IsCompact (bodiesAt i x) ∧
    bodiesAt i x⊆ball ∧ (interior (bodiesAt i x)).Nonempty ∧
    ∃ F : Set Triple,F.Finite ∧ convexHull ℝ F=bodiesAt i x := by
  obtain ⟨fin,compact⟩:=original_components i x
  let P:=presentations i
  exact ⟨finite_halfspaces P.packets P.symmetric P.supports x fin,compact.image flatContinuous,
    region_in_ball _ _,region_full _ _,finite_hull P.packets P.symmetric P.supports x fin⟩

theorem packing_geometry (i : Fin 14) :
    (∀ p : Point,∃ x,flat p∈bodiesAt i x) ∧
    (∀ K : Set Triple,IsCompact K → K⊆ball → {U : Set Triple | U∈range (bodiesAt i) ∧ (U∩K).Nonempty}.Finite) ∧
    ∀ x y,bodiesAt i x≠bodiesAt i y → Disjoint (interior (bodiesAt i x)) (interior (bodiesAt i y)) :=
  ⟨physical_cover (presentations i).packets _,physical_local_finiteness (presentations i).packets (presentations i).symmetric,
    physical_interiors (presentations i).packets (presentations i).symmetric⟩

/-- Exact remaining physical axioms for each of the fourteen concrete
developments. Both implications refer to the manuscript's PhysicalTiling. -/
theorem physical_tiling_iff (i : Fin 14) :
    PhysicalTiling (length true) (bodiesAt i) ↔
      (∀ x l,FacetPlane (bodiesAt i x) l → ∃ f,even f ∧ ChordFace f (length true) (sectionOn (bodiesAt i x) l)) ∧
      (∀ x y,bodiesAt i x≠bodiesAt i y → IsExtreme ℝ (bodiesAt i x) (bodiesAt i x∩bodiesAt i y)) ∧
      (∀ p z : Point,(∃ x,flat p∈(bodiesAt i x).extremePoints ℝ) →
        (∃ y,flat z∈(bodiesAt i y).extremePoints ℝ) →
        ∃ g : GroupOfMotions,push g (bodyFamily (bodiesAt i))=bodyFamily (bodiesAt i) ∧ g.val p=z) := by
  constructor
  · exact fun X=>⟨fun x=>(X.cells x).regular,X.faces,X.vertexTransitive⟩
  · rintro ⟨regular,faces,vertices⟩
    obtain ⟨cover,loc,dis⟩:=packing_geometry i
    refine ⟨?_,cover,loc,faces,dis,vertices⟩
    intro x
    obtain ⟨half,compact,inBall,full,_⟩:=actual_polyhedra i x
    exact ⟨half,compact,inBall,full,regular x⟩
end
end SquareHex.MixedMoves.Marked.NativeWalls.E01
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E01.actual_polyhedra
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E01.packing_geometry
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E01.physical_tiling_iff
