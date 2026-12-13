import NativeGroupingRecovery
import NativeExteriorPolygons

/-! The canonical subdivision restricts to a single polygon and its faces
on every exterior facet. This holds for any measured square/hexagon native
cell and uses no proposed atom list, register, or vertex transitivity. -/
namespace SquareHex.NativeSites
open Set Census Census.Geometry Census.Geometry.Orientation
open FreeInventory.Variable.Polygon SquareHex.NativeWall SquareHex.NativeBelt SquareHex.Section
noncomputable section

private theorem zero_extreme (A : Set Triple) (l : Triple →ᵃ[ℝ] ℝ)
    (pos : ∀ x∈A, 0≤l x) : IsExtreme ℝ A (A∩{x | l x=0}) := by
  refine ⟨inter_subset_left,?_⟩
  intro x hx y hy z hz seg
  obtain ⟨t,ht,e⟩ := openSegment_eq_image_lineMap ℝ x y ▸ seg
  have h := hz.2
  change l z=0 at h
  rw [←e,l.apply_lineMap,AffineMap.lineMap_apply_ring] at h
  refine ⟨hx,le_antisymm ?_ (pos x hx)⟩
  by_contra! lt
  linarith only [h,mul_pos (sub_pos.mpr ht.2) lt,mul_nonneg ht.1.le (pos y hy)]

/-- Intersecting with a face of a larger set gives a face in any subset. -/
theorem restrict_face {A B F : Set Triple} (h : IsExtreme ℝ A F) (sub : B⊆A) :
    IsExtreme ℝ B (B∩F) :=
  ⟨inter_subset_left, fun _ hx _ hy _ hz seg =>
    ⟨hx,h.left_mem_of_mem_openSegment (sub hx) (sub hy) hz.2 seg⟩⟩

variable {I : Type*} [Finite I] (C : CellData I) {a : Point}

theorem block_subset_cell (base : Vertex C a) {B} (block : B∈fullBlocks C a) : B⊆nativeBody C :=
  fun _ hx=>full_dual_cover C base ▸ mem_sUnion_of_mem hx block

theorem block_intersection_face (base : Vertex C a) {B D} (hb : B∈fullBlocks C a) (hd : D∈fullBlocks C a) :
    IsExtreme ℝ B (B∩D) := by
  by_cases id : B=D
  · simpa [id] using (IsExtreme.refl ℝ D)
  · obtain ⟨_,l,_,pos,_,eq,_⟩ := full_dual_faces C base hb hd id
    exact eq ▸ zero_extreme B l pos

omit [Finite I] in
theorem facet_chart (i : I) : flat '' facets C.rows i=nativeBody C∩{x | affineRow (C.rows i) x=0} := by
  ext x; constructor
  · rintro ⟨v,h,rfl⟩; exact h
  · rintro ⟨h,z⟩; exact ⟨kleinEquiv.symm ⟨x,C.inBall h⟩,⟨h,z⟩,rfl⟩

omit [Finite I] in
theorem facet_is_face (i : I) : IsExtreme ℝ (nativeBody C) (flat '' facets C.rows i) := by
  rw [facet_chart]
  simpa using zero_extreme (nativeBody C) (-(affineRow (C.rows i))) (fun x hx=>neg_nonneg.mpr (hx i))

/-- Every block meets an exterior polygon in a face of both the block and
the polygon. In particular the subdivision cannot insert boundary vertices. -/
theorem exterior_trace (base : Vertex C a) {B} (block : B∈fullBlocks C a) (i : I) :
    IsExtreme ℝ B (B∩flat '' facets C.rows i) ∧
    IsExtreme ℝ (flat '' facets C.rows i) (B∩flat '' facets C.rows i) := by
  refine ⟨restrict_face (facet_is_face C i) (block_subset_cell C base block),?_⟩
  obtain ⟨f,P,kind,face⟩ := C.regular i
  obtain ⟨D,hd,whole⟩ := full_exterior_facet C base P kind face
  have inc : flat '' facets C.rows i ⊆ D := whole ▸ inter_subset_left
  have h := restrict_face (block_intersection_face C base hd block) inc
  have eq : (flat '' facets C.rows i)∩(D∩B)=B∩flat '' facets C.rows i :=
    Set.ext (fun _=>⟨fun t=>⟨t.2.2,t.1⟩,fun t=>⟨t.2,inc t.2,t.1⟩⟩)
  exact eq ▸ h

theorem block_vertex_dichotomy (base : Vertex C a) {B} (block : B∈fullBlocks C a)
    {p : Point} (vertex : flat p∈B.extremePoints ℝ) :
    Vertex C p ∨ flat p∈interior (nativeBody C) := by
  by_cases inside : flat p∈interior (nativeBody C)
  · exact Or.inr inside
  left
  have mem := block_subset_cell C base block vertex.1
  obtain ⟨i,z⟩ : ∃ i,affineRow (C.rows i) (flat p)=0 := by
    by_contra! h
    exact inside ((strict_inside C _).mpr (fun i=>(mem i).lt_of_ne (h i)))
  have onFace : flat p∈flat '' facets C.rows i := ⟨p,⟨mem,z⟩,rfl⟩
  have trace := exterior_trace C base block i
  have extreme := trace.2.extremePoints_subset_extremePoints
    (inter_extremePoints_subset_extremePoints_of_subset (B:=B∩flat '' facets C.rows i) inter_subset_left
      ⟨⟨vertex.1,onFace⟩,vertex⟩)
  obtain ⟨f,P,_,face⟩ := C.regular i
  rw [flat_facet_hull C P face] at extreme
  obtain ⟨q,hq,eq⟩ := extremePoints_convexHull_subset extreme
  exact ⟨i,f,P,face,flat_inj eq ▸ hq⟩

end
end SquareHex.NativeSites
#print axioms SquareHex.NativeSites.exterior_trace
#print axioms SquareHex.NativeSites.block_vertex_dichotomy
