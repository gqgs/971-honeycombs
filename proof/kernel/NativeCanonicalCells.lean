import NativeGlobalBlockFaces
import NativeUnmarkedGroups

/-! The input to intrinsic registration contains only a finite native facet
system. The finite atomic groups, their body geometry and their motion law
are constructed from the native cell itself. -/
namespace SquareHex.MixedMoves.Canonical
open Set Census Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites
open FreeInventory.Variable.Polygon SquareHex.NativeWall SquareHex.NativeBelt SquareHex.Section
noncomputable section

structure MeasuredCell where
  F : Type
  [finiteF : Finite F]
  native : CellData F
attribute [instance] MeasuredCell.finiteF

def MeasuredCell.body (P : MeasuredCell) : Set Point := flat ⁻¹' nativeBody P.native
def MeasuredCell.anchor (P : MeasuredCell) := (vertex_exists P.native).choose
theorem MeasuredCell.isVertex (P : MeasuredCell) : Vertex P.native P.anchor := (vertex_exists P.native).choose_spec
def MeasuredCell.pieces (P : MeasuredCell) : Set (Set Point) :=
  (fun B=>flat ⁻¹' B) '' fullBlocks P.native P.anchor

theorem MeasuredCell.finite_pieces (P : MeasuredCell) : P.pieces.Finite :=
  (blocks_finite P.native P.anchor).image _

theorem MeasuredCell.union_pieces (P : MeasuredCell) : ⋃₀ P.pieces=P.body := by
  ext p
  change (∃ A∈(fun B=>flat ⁻¹' B) '' _,p∈A) ↔ flat p∈nativeBody P.native
  rw [←full_dual_cover P.native P.isVertex]
  exact ⟨fun ⟨_,⟨B,h,rfl⟩,m⟩=>⟨B,h,m⟩,fun ⟨B,h,m⟩=>⟨_,⟨B,h,rfl⟩,m⟩⟩

theorem MeasuredCell.blocks_at (P : MeasuredCell) {a : Point} (v : Vertex P.native a) :
    fullBlocks P.native a=fullBlocks P.native P.anchor := by
  have sites : physicalSites P.native a=physicalSites P.native P.anchor := by
    unfold physicalSites; rw [anchor_independent P.native v P.isVertex]
  unfold fullBlocks; rw [sites]

theorem MeasuredCell.motion_vertex (P Q : MeasuredCell) (g : Motion)
    (h : BodyMotion P.native Q.native g) {x : Point} (vx : Vertex P.native x) :
    Vertex Q.native (g.toEquiv x) := by
  obtain ⟨i,f,U,face,pv⟩ := vx
  obtain ⟨t,V,k,vf⟩ := P.native.regular i
  have same : U.vertices=V.vertices := by ext z; rw [←U.peaks,←V.peaks,face,vf]
  obtain ⟨j,eq⟩ := same ▸ pv
  let R := shifted V (j.val:ℤ)
  have ed : Edge P.native x (R.vertex 1) :=
    ⟨i,t,R,k,(shifted_body _ _).trans vf,by simpa [R,shifted,CyclicPolygon.point] using eq,rfl⟩
  exact (edge_vertices (((body_recovers_edges P.native Q.native h).2.2 _ _).mp ed)).1

theorem group_motion_iff (P Q : MeasuredCell) (g : Motion) :
    g.toEquiv '' P.body=Q.body ↔ (fun A : Set Point=>g.toEquiv '' A) '' P.pieces=Q.pieces := by
  constructor
  · intro eq
    have move : BodyMotion P.native Q.native g := by
      intro x; change x∈P.body ↔ g.toEquiv x∈Q.body
      rw [←eq,g.toEquiv.injective.mem_set_image]
    have h := intrinsic_subdivision_motion P.native Q.native move P.isVertex
    rw [Q.blocks_at (P.motion_vertex Q g move P.isVertex)] at h
    simpa only [MeasuredCell.pieces,image_image,Function.comp_def] using h
  · intro eq
    rw [←P.union_pieces,←Q.union_pieces,←eq]
    ext x
    constructor
    · rintro ⟨p,⟨A,mem,inside⟩,rfl⟩; exact ⟨_,⟨A,mem,rfl⟩,p,inside,rfl⟩
    · rintro ⟨_,⟨A,mem,rfl⟩,p,inside,rfl⟩; exact ⟨p,⟨A,mem,inside⟩,rfl⟩

def bodies {I : Type*} (P : I→MeasuredCell) := range (fun i=>(P i).body)
def nativeAtoms {I : Type*} (P : I→MeasuredCell) := {A : Set Point | ∃ i,A∈(P i).pieces}
def sameOwner {I : Type*} (P : I→MeasuredCell) (X Y : Set Point) :=
  ∃ i,X∈(P i).pieces ∧ Y∈(P i).pieces

private theorem match_owners {I J : Type*} (P : I→MeasuredCell) (Q : J→MeasuredCell) (g : Motion)
    (h : (fun A : Set Point=>g.toEquiv '' A) '' bodies P=bodies Q) :
    (∀ i,∃ j,(fun A : Set Point=>g.toEquiv '' A) '' (P i).pieces=(Q j).pieces) ∧
    (∀ j,∃ i,(fun A : Set Point=>g.toEquiv '' A) '' (P i).pieces=(Q j).pieces) := by
  constructor
  · intro i
    have mem : g.toEquiv '' (P i).body∈bodies Q := h ▸ mem_image_of_mem _ (mem_range_self i)
    obtain ⟨j,eq⟩ := mem
    exact ⟨j,(group_motion_iff _ _ _).mp eq.symm⟩
  · intro j
    have mem := h.symm ▸ (show (Q j).body∈bodies Q from mem_range_self j)
    obtain ⟨_,⟨i,rfl⟩,eq⟩ := mem
    exact ⟨i,(group_motion_iff _ _ _).mp eq⟩

theorem atoms_of_native {I J : Type*} (P : I→MeasuredCell) (Q : J→MeasuredCell) (g : Motion)
    (h : (fun A : Set Point=>g.toEquiv '' A) '' bodies P=bodies Q) :
    (fun A : Set Point=>g.toEquiv '' A) '' nativeAtoms P=nativeAtoms Q := by
  obtain ⟨l,r⟩ := match_owners P Q g h
  ext A; constructor
  · rintro ⟨B,⟨i,m⟩,rfl⟩
    obtain ⟨j,eq⟩ := l i
    exact ⟨j,eq ▸ mem_image_of_mem _ m⟩
  · rintro ⟨j,m⟩
    obtain ⟨i,eq⟩ := r j
    obtain ⟨B,k,e⟩ := eq.symm ▸ m
    exact ⟨B,⟨i,k⟩,e⟩

theorem unmarked_preserves_deletion {I J : Type*} (P : I→MeasuredCell) (Q : J→MeasuredCell) (g : Motion)
    (h : (fun A : Set Point=>g.toEquiv '' A) '' bodies P=bodies Q) (X Y : Set Point) :
    sameOwner P X Y ↔ sameOwner Q (g.toEquiv '' X) (g.toEquiv '' Y) := by
  obtain ⟨l,r⟩ := match_owners P Q g h
  constructor
  · rintro ⟨i,x,y⟩
    obtain ⟨j,eq⟩ := l i
    exact ⟨j,eq ▸ mem_image_of_mem _ x,eq ▸ mem_image_of_mem _ y⟩
  · rintro ⟨j,x,y⟩
    obtain ⟨i,eq⟩ := r j
    have inj : Function.Injective (fun A : Set Point=>g.toEquiv '' A) := g.toEquiv.injective.image_injective
    exact ⟨i,inj.mem_set_image.mp (eq.symm ▸ x),inj.mem_set_image.mp (eq.symm ▸ y)⟩

end
end SquareHex.MixedMoves.Canonical
#print axioms SquareHex.MixedMoves.Canonical.MeasuredCell.union_pieces
#print axioms SquareHex.MixedMoves.Canonical.group_motion_iff
#print axioms SquareHex.MixedMoves.Canonical.atoms_of_native
#print axioms SquareHex.MixedMoves.Canonical.unmarked_preserves_deletion
