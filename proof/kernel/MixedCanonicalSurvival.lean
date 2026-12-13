import CanonicalMixedNativeFlagCover
import NativeMotionFaces

/-! At the two mixed metrics the only possible obstruction to transferring
native vertex transitivity is an actual interior block vertex. The statements
use the canonical blocks of a measured native cell with no proposed grouping. -/
namespace SquareHex.MixedMoves.Canonical
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation
open SquareHex.RootCodes SquareHex.NativeSites FreeInventory.Variable.Polygon
open KleinFans Template Internal Marked
noncomputable section
variable {I : Type*} {b : Bool} {P : I→MeasuredCell}

theorem frame_vertex_extreme (f : Frame) : flat (pointAt b f 0)∈(flat '' solidAt b f).extremePoints ℝ := by
  obtain ⟨t,g⟩ := f
  have legal : ∀ t,siteCode t 0∈modelVertices (shape t) := by decide
  have e := extreme_site (edge_positive b) (shape t) ⟨siteCode t 0,legal t⟩
  change flat (site b t 0)∈(convexHull ℝ (flat '' modelPoints b t)).extremePoints ℝ at e
  rw [←flat_hull] at e
  change flat (g.val (sourcePoint b t 0))∈(flat '' (g.val '' pointHull (modelPoints b t))).extremePoints ℝ
  rw [material_vertex]; exact move_extreme_vertex (representation.motion g) e

private theorem block_chart {C : MeasuredCell} {B : Set Triple} (h : B∈fullBlocks C.native C.anchor) :
    flat '' (flat ⁻¹' B)=B := by
  refine Subset.antisymm (image_preimage_subset ..) ?_
  intro u hu
  let p := kleinEquiv.symm ⟨u,C.native.inBall (block_subset_cell C.native C.isVertex h hu)⟩
  have eq : flat p=u := congrArg Subtype.val (kleinEquiv.apply_symm_apply _)
  exact ⟨p,show flat p∈B from eq.symm ▸ hu,eq⟩

theorem frame_owner_vertex (x : Frames b P) {i : I} (owner : solidAt b x.val∈(P i).pieces) :
    Vertex (P i).native (pointAt b x.val 0) ∨ flat (pointAt b x.val 0)∈interior (nativeBody (P i).native) := by
  obtain ⟨B,block,eq⟩ := owner
  have e := frame_vertex_extreme (b:=b) x.val
  rw [←eq,block_chart block] at e
  exact block_vertex_dichotomy (P i).native (P i).isVertex block e

def NativeVertex (P : I→MeasuredCell) (p : Point) := ∃ i,Vertex (P i).native p
def NativeVertexTransitive (P : I→MeasuredCell) := ∀ p q,NativeVertex P p → NativeVertex P q →
  ∃ g : full P,g.val.val p=q

/-- The residual local condition involves only vertices of full Delaunay
blocks and strict interiors. It ranges over one native cell at a time. -/
def InteriorSitesAbsent (C : MeasuredCell) := ∀ B∈fullBlocks C.native C.anchor,
  Disjoint (B.extremePoints ℝ) (interior (nativeBody C.native))

theorem vertex_transfers (noInterior : ∀ i,InteriorSitesAbsent (P i)) (x : Frames b P) :
    NativeVertex P (pointAt b x.val 0) := by
  obtain ⟨i,owner⟩ := x.property
  refine ⟨i,(frame_owner_vertex x owner).resolve_right ?_⟩
  obtain ⟨B,block,eq⟩ := owner
  have e := frame_vertex_extreme (b:=b) x.val
  rw [←eq,block_chart block] at e
  exact fun inside=>Set.disjoint_left.mp (noInterior i B block) e inside

theorem atomic_transitive_of_survival (native : NativeVertexTransitive P)
    (noInterior : ∀ i,InteriorSitesAbsent (P i)) (x : Frames b P) :
    PointTransitiveAt b P (pointAt b x.val 0) :=
  fun y=>native _ _ (vertex_transfers noInterior y) (vertex_transfers noInterior x)

/-- Coverage and Delaunay shape recognition have already reduced the mixed
palette to excluding a physical truncated octahedron at the specified length. -/
theorem palette_of_exclusion (lengths : ∀ i,(P i).native.edgeCosh=length b)
    (excluded : ∀ i B, B∈fullBlocks (P i).native (P i).anchor → ∀ g : Motion,
      g.toEquiv '' (flat ⁻¹' B)≠flat ⁻¹' prototypeBody .trunc (length b)) : palette b P := by
  rintro A ⟨i,B,hb,rfl⟩
  obtain ⟨k,g,hg⟩ := block_ambient_shape (P i).native (P i).isVertex hb
  rw [lengths] at hg
  have inv : g.toEquiv.symm '' (flat ⁻¹' prototypeBody k (length b))=flat ⁻¹' B := by rw [←hg,Equiv.symm_image_image]
  let m : GroupOfMotions := ⟨g.inv.toEquiv,g.inv.metric⟩
  cases k with
  | cube => exact ⟨(0,m),inv⟩
  | prism => exact ⟨(1,m),inv⟩
  | trunc => exact (excluded i B hb g hg).elim

end
end SquareHex.MixedMoves.Canonical
#print axioms SquareHex.MixedMoves.Canonical.frame_owner_vertex
#print axioms SquareHex.MixedMoves.Canonical.vertex_transfers
#print axioms SquareHex.MixedMoves.Canonical.atomic_transitive_of_survival
#print axioms SquareHex.MixedMoves.Canonical.palette_of_exclusion
