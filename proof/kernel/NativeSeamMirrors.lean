import NativeSubdivisionRecovery

/-! A measured mirror passes through whole common facets and edges of
two physical atoms. No gallery or generic-point assumption is needed. -/
namespace SquareHex.NativeSites
open Set Census Census.Geometry Census.Geometry.Orientation Census.Projective
open FreeInventory.Variable FreeInventory.Variable.Polygon FreeInventory.Klein
open SquareHex.NativeWall SquareHex.NativeBelt SquareHex.Section
noncomputable section

def mirrorForm (d : R4) := affineRow (fun j => (weight j:ℝ)*d j)
def mirrorPlane (d : R4) : Set Triple := {x | mirrorForm d x=0}

theorem mirror_eval (d : R4) (p : Point) :
    mirrorForm d (flat p)=lor d (unitLift p)*radius p := row_at _ _
theorem mirror_at (d : R4) (p : Point) : flat p∈mirrorPlane d ↔ lor d (unitLift p)=0 := by
  change mirrorForm d (flat p)=0 ↔ _
  rw [mirror_eval,mul_eq_zero,or_iff_left (radius_pos _).ne']

variable {I J : Type*} [Finite I] [Finite J] (C : CellData I) (D : CellData J)

/-- The possible intersections through a point of two distinct
physical polyhedra in a face-to-face grouping. -/
inductive Contact (p : Point) : Prop where
  | vertex (v : Vertex C p)
  | edge (u v : Point) (left : Edge C u v) (right : Edge D u v)
      (onEdge : flat p∈segment ℝ (flat u) (flat v))
  | facet (i : I) (j : J) (same : facets C.rows i=facets D.rows j) (onFacet : p∈facets C.rows i)

omit [Finite J] in
private theorem edge_crosses {p u v : Point} (w : Walls C) (hit : probe C w p=0)
    (ed : Edge C u v) (onEdge : flat p∈segment ℝ (flat u) (flat v)) :
    probe C w u*probe C w v<0 := by
  let l := mirrorForm (normal C w)
  have id (x : Point) : l (flat x)=probe C w x*radius x := mirror_eval _ _
  have e : l (flat p)=0 := by rw [id,hit,zero_mul]
  have n (z : Point) (h : Vertex C z) : probe C w z≠0 := wall_off_vertices C w.property.choose_spec.choose_spec.1 h
  obtain ⟨uu,vv⟩ := edge_vertices ed
  rcases lt_or_gt_of_ne (n _ uu) with a|a <;> rcases lt_or_gt_of_ne (n _ vv) with b|b
  · have cv := (convex_Iio (0:ℝ)).affine_preimage l
    have neg := cv.segment_subset (show l (flat u)<0 by rw [id]; exact mul_neg_of_neg_of_pos a (radius_pos _))
      (show l (flat v)<0 by rw [id]; exact mul_neg_of_neg_of_pos b (radius_pos _)) onEdge
    exact ((show l (flat p)<0 from neg).ne e).elim
  · exact mul_neg_of_neg_of_pos a b
  · exact mul_neg_of_pos_of_neg a b
  · have cv := (convex_Ioi (0:ℝ)).affine_preimage l
    have pos := cv.segment_subset (show 0<l (flat u) by rw [id]; exact mul_pos a (radius_pos _))
      (show 0<l (flat v) by rw [id]; exact mul_pos b (radius_pos _)) onEdge
    exact ((show 0<l (flat p) from pos).ne' e).elim

omit [Finite J] in
theorem root_across_contact {p : Point} {d : R4} (c : Contact C D p) (h : d∈rootsAt C p) :
    d∈rootsAt D p := by
  obtain ⟨⟨w,aw⟩,hit⟩ := h
  have zero : probe C w p=0 := by
    change lor (normal C w) (unitLift p)=0
    rcases aw with e|e
    · simpa only [e] using hit
    · simpa only [e,lor_neg_left,neg_eq_zero] using hit
  refine ⟨?_,hit⟩
  have trans {v} (al : aligned (normal C w) v) (vd : v∈directions D) : d∈directions D := by
    obtain ⟨z,q⟩ := vd
    exact ⟨z,aligned_comp aw (aligned_comp al q)⟩
  cases c with
  | vertex v => exact ((wall_off_vertices C w.property.choose_spec.choose_spec.1 v) zero).elim
  | edge u v le re onEdge =>
    have al := crossing_displacement C w.property.choose_spec.choose_spec.1 le (edge_crosses C w zero le onEdge)
    exact trans (aligned_symm al) (edge_direction D re)
  | facet i j same here =>
    obtain ⟨f,P,kind,face,al⟩ := measured_facet_wall C w here zero
    exact trans (aligned_symm al) (edge_direction D ⟨j,f,P,kind,face.trans same,rfl,rfl⟩)

end
end SquareHex.NativeSites
#print axioms SquareHex.NativeSites.root_across_contact
