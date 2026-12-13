import MixedFlagIncidenceTags
import CanonicalMixedNativeOwnerComponents

/-! Native face incidence implies proper rank-matched intersections for
the physical flag tetrahedra of the canonical cube/prism atoms. -/
namespace SquareHex.MixedMoves.Canonical
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation
open SquareHex.NativeSites SquareHex.RootCodes FreeInventory.Variable.Polygon
open KleinFans Template Internal Marked
noncomputable section
variable {I : Type*} {b : Bool} {P : I→MeasuredCell}

/-- A native body meets another native body in a face. Quantification over
both orders supplies the two face conditions. Convexity is automatic. -/
def NativeFaces (P : I→MeasuredCell) := ∀ i j,(P i).body≠(P j).body →
    IsExtreme ℝ (nativeBody (P i).native) (nativeBody (P i).native ∩ nativeBody (P j).native)

theorem MeasuredCell.actual_block (U : MeasuredCell) {A : Set Point} (m : A∈U.pieces) :
    flat '' A∈fullBlocks U.native U.anchor := by
  obtain ⟨B,h,rfl⟩ := m
  have eq : flat '' (flat ⁻¹' B)=B := by
    refine Subset.antisymm (image_preimage_subset ..) ?_
    intro z hz
    let p := kleinEquiv.symm ⟨z,U.native.inBall (block_subset_cell U.native U.isVertex h hz)⟩
    have id : flat p=z := congrArg Subtype.val (kleinEquiv.apply_symm_apply _)
    exact ⟨p,show flat p∈B from id.symm ▸ hz,id⟩
  exact eq.symm ▸ h

theorem atomic_common_face (native : NativeFaces P) (apart : InteriorSeparated P)
    {A B : Set Point} (a : A∈nativeAtoms P) (b : B∈nativeAtoms P) :
    IsExtreme ℝ (flat '' A) (flat '' A∩flat '' B) := by
  obtain ⟨i,hi⟩ := a; obtain ⟨j,hj⟩ := b
  by_cases same : (P i).body=(P j).body
  · have e : Motion.id.toEquiv '' (P i).body=(P j).body := (image_id _).trans same
    have pieces : (P i).pieces=(P j).pieces := by simpa [Motion.id] using (group_motion_iff _ _ _).mp e
    exact block_intersection_face (P i).native (P i).isVertex ((P i).actual_block hi) ((P i).actual_block (pieces.symm ▸ hj))
  · exact blocks_across_owners _ _ (P i).isVertex (P j).isVertex ((P i).actual_block hi) ((P j).actual_block hj)
      (apart _ _ same) (native _ _ same)

private theorem subfaces {A B F G : Set Triple} (ab : IsExtreme ℝ A (A∩B))
    (ff : F⊆A) (gg : IsExtreme ℝ B G) : IsExtreme ℝ F (F∩G) := by
  refine ⟨inter_subset_left,?_⟩
  intro x hx y hy z hz seg
  have both : z∈A∩B := ⟨ff hz.1,gg.subset hz.2⟩
  have xb := (ab.left_mem_of_mem_openSegment (ff hx) (ff hy) both seg).2
  have yb := (ab.right_mem_of_mem_openSegment (ff hx) (ff hy) both seg).2
  exact ⟨hx,gg.left_mem_of_mem_openSegment xb yb hz.2 seg⟩

private theorem region_chart (x : Frame) : regionOf b x=convexHull ℝ (range (Carriers.chain b x).corner) := by
  change cut (chamber b x).ray=_
  rw [(chamber b x).section_hull]; congr 2; funext j
  obtain ⟨u,pos,eq⟩ := scaled_corner b x j
  rw [eq,normalized_lift _ pos]; rfl

/-- This is the physical rank-intersection hypothesis of registration.
No separations of flag tetrahedra or combinatorial labels enter the input. -/
theorem physical_ranked_intersections (native : NativeFaces P) (apart : InteriorSeparated P) :
    RankedIntersections b P := by
  classical
  intro x y ne
  let C := Carriers.chain b x.val
  let D := Carriers.chain b y.val
  have left (i j : I4) : IsExtreme ℝ (C.carrier i) (C.carrier i∩D.carrier j) :=
    subfaces (atomic_common_face native apart x.property y.property) (Carriers.facet b x.val i).subset (Carriers.facet b y.val j)
  have right (i j : I4) : IsExtreme ℝ (D.carrier j) (C.carrier i∩D.carrier j) :=
    inter_comm (D.carrier j) (C.carrier i) ▸ subfaces (atomic_common_face native apart y.property x.property)
      (Carriers.facet b y.val j).subset (Carriers.facet b x.val i)
  have hull := Chains.common_corners C D left right (fun i j e=>by
    obtain ⟨rk,id⟩ := Carriers.center_class e; exact ⟨rk,congrArg flat id⟩)
  have missing : ∃ j : I4,pointAt b x.val j≠pointAt b y.val j := by
    by_contra! eq
    have faces (i : I4) : C.carrier i=D.carrier i := by
      have v : C.corner i=D.corner i := congrArg flat (eq i)
      have cf := C.center i _ ((C.convex i).inter (D.convex i)) (left i i) ⟨C.inside i,v.symm ▸ D.inside i⟩
      have df := D.center i _ ((C.convex i).inter (D.convex i)) (right i i) ⟨v ▸ C.inside i,D.inside i⟩
      exact Subset.antisymm (cf.trans inter_subset_right) (df.trans inter_subset_left)
    have t := Carriers.tag_from_faces faces
    exact ne (Subtype.ext (tuple_injective b (Prod.ext t (funext eq))))
  obtain ⟨k,diff⟩ := missing
  refine ⟨k,?_⟩
  rw [region_chart,region_chart]; change convexHull ℝ (range C.corner) ∩ convexHull ℝ (range D.corner)⊆_
  rw [hull]; apply convexHull_mono
  rintro _ ⟨j,id,rfl⟩
  have same := flat_inj (show flat (pointAt b x.val j)=flat (pointAt b y.val j) from id)
  exact ⟨j,fun e=>diff (e ▸ same),same,rfl⟩

end
end SquareHex.MixedMoves.Canonical
#print axioms SquareHex.MixedMoves.Canonical.atomic_common_face
#print axioms SquareHex.MixedMoves.Canonical.physical_ranked_intersections
