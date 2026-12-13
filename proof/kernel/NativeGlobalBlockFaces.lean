import NativeBlockBoundaryFaces

/-! The intrinsic atomic cells of face-to-face measured native families meet
in common convex faces, including at contacts between different owners. -/
namespace SquareHex.NativeSites
open Set Census Census.Geometry Census.Geometry.Orientation
open FreeInventory.Variable.Polygon SquareHex.NativeWall SquareHex.NativeBelt SquareHex.Section
noncomputable section
variable {I J : Type*} [Finite I] [Finite J] (C : CellData I) (D : CellData J)

omit [Finite J] in
private theorem outside_interior {x : Triple} (hx : x∈nativeBody C)
    (disj : Disjoint (interior (nativeBody C)) (interior (nativeBody D))) :
    x∉interior (nativeBody D) := by
  have full : (interior (nativeBody C)).Nonempty :=
    ⟨C.interiorPoint,(strict_inside C _).mpr C.strict⟩
  have cl := (nativeConvex C).closure_interior_eq_closure_of_nonempty_interior full
  have near : x∈closure (interior (nativeBody C)) := cl.symm ▸ subset_closure hx
  intro hd
  obtain ⟨y,yd,yc⟩ := mem_closure_iff.mp near _ isOpen_interior hd
  exact Set.disjoint_left.mp disj yc yd

/-- One-sided native proper-face incidence suffices for the corresponding
one-sided face assertion on any chosen pair of full-dimensional atoms. -/
theorem blocks_across_owners {a d : Point} (ca : Vertex C a) (da : Vertex D d)
    {B T : Set Triple} (hb : B∈fullBlocks C a) (ht : T∈fullBlocks D d)
    (disj : Disjoint (interior (nativeBody C)) (interior (nativeBody D)))
    (face : IsExtreme ℝ (nativeBody C) (nativeBody C∩nativeBody D)) :
    IsExtreme ℝ B (B∩T) := by
  have bc := block_subset_cell C ca hb
  have td := block_subset_cell D da ht
  refine ⟨inter_subset_left,?_⟩
  intro x hx y hy z hz seg
  have zc := bc hz.1
  have zd := td hz.2
  have xd := (face.left_mem_of_mem_openSegment (bc hx) (bc hy) ⟨zc,zd⟩ seg).2
  have yd := (face.right_mem_of_mem_openSegment (bc hx) (bc hy) ⟨zc,zd⟩ seg).2
  have boundary := outside_interior C D zc disj
  obtain ⟨i,zero⟩ : ∃ i,affineRow (D.rows i) z=0 := by
    by_contra! h; exact boundary ((strict_inside D _).mpr (fun i=>(zd i).lt_of_ne (h i)))
  have zf : z∈flat '' facets D.rows i := facet_chart D i ▸ ⟨zd,zero⟩
  have f := facet_is_face D i
  have xf := f.left_mem_of_mem_openSegment xd yd zf seg
  have yf := f.right_mem_of_mem_openSegment xd yd zf seg
  exact ⟨hx,((exterior_trace D da ht i).2.left_mem_of_mem_openSegment xf yf ⟨hz.2,zf⟩ seg).1⟩

/-- Native face-to-face incidence passes to the intrinsic atom family.
For body sets, a convex extreme subset is precisely a convex face. -/
theorem canonical_common_face {a d : Point} (ca : Vertex C a) (da : Vertex D d)
    {B T : Set Triple} (hb : B∈fullBlocks C a) (ht : T∈fullBlocks D d)
    (apart : Disjoint (interior (nativeBody C)) (interior (nativeBody D)))
    (left : IsExtreme ℝ (nativeBody C) (nativeBody C∩nativeBody D))
    (right : IsExtreme ℝ (nativeBody D) (nativeBody D∩nativeBody C)) :
    Convex ℝ (B∩T) ∧ IsExtreme ℝ B (B∩T) ∧ IsExtreme ℝ T (B∩T) := by
  have cb : Convex ℝ B := by obtain ⟨_,q,_,rfl⟩ := hb; exact convex_convexHull _ _
  have ct : Convex ℝ T := by obtain ⟨_,q,_,rfl⟩ := ht; exact convex_convexHull _ _
  exact ⟨cb.inter ct,blocks_across_owners C D ca da hb ht apart left,
    inter_comm T B ▸ blocks_across_owners D C da ca ht hb apart.symm right⟩

end
end SquareHex.NativeSites
#print axioms SquareHex.NativeSites.blocks_across_owners
#print axioms SquareHex.NativeSites.canonical_common_face
