import NativeBeltRecovery
import ZoneSiteSupport

/-! Signs of the actual native edge bisectors recover the boundary
vertices in the signed wall-site formula. All displacements below are
differences of future-unit Lorentz lifts in the released Klein model. -/
namespace SquareHex.NativeSites
open Set Census Census.Geometry Census.Geometry.Orientation Census.Projective
open FreeInventory.Variable FreeInventory.Variable.Polygon FreeInventory.Klein
open SquareHex.NativeWall SquareHex.NativeBelt SquareHex.Section

noncomputable section
variable {I : Type*} [Finite I]
structure CellData (I : Type*) where
  rows : I → R4
  regular : ∀ i, ∃ f, ∃ P : CyclicPolygon f, even f ∧ P.body=facets rows i
  edgeCosh : ℝ
  length : ∀ i a b, Named (facets rows) i a b → pairing a b=edgeCosh
  compact : IsCompact (poly (fun i => affineRow (rows i)))
  inBall : poly (fun i => affineRow (rows i)) ⊆ ball
  interiorPoint : Triple
  strict : ∀ i, affineRow (rows i) interiorPoint < 0

def Edge (C : CellData I) (u v : Point) := ∃ i, Named (facets C.rows) i u v
def Vertex (C : CellData I) (u : Point) := ∃ i f, ∃ P : CyclicPolygon f,
    P.body=facets C.rows i ∧ u ∈ P.vertices

def aligned (d e : R4) := d=e ∨ d= -e
private theorem trans_aligned {d e f : R4} (a : aligned d e) (b : aligned e f) : aligned d f := by
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> simp [aligned]

omit [Finite I] in
private theorem reach_normal {F : I → Cell} {a b u v} (h : Reach F a b u v) : aligned (delta u v) (delta a b) := by
  induction h with
  | start => exact Or.inl rfl
  | opposite P k face first last prior ih =>
    apply trans_aligned _ ih
    rw [←first,←last]; exact Or.inr (by simpa using opposite_delta P k 0)

private theorem product_eq {a b u v : Point} (c : aligned (delta a b) (delta u v)) (p z : Point) :
    value (row a b) p * value (row a b) z = value (row u v) p * value (row u v) z := by
  rcases c with h|h <;> simp [value,evalRow,row,h,linear,Finset.sum_neg_distrib]

omit [Finite I] in
theorem edge_vertices {C : CellData I} {u v} (ed : Edge C u v) : Vertex C u ∧ Vertex C v := by
  obtain ⟨i,f,P,k,face,rfl,rfl⟩ := ed
  have d : 1<order f := by rcases k with rfl|rfl <;> decide
  exact ⟨⟨i,f,P,face,⟨⟨0,by omega⟩,rfl⟩⟩,⟨i,f,P,face,⟨⟨1,d⟩,rfl⟩⟩⟩

theorem wall_off_vertices (C : CellData I) {u v p} (ed : Edge C u v) (vert : Vertex C p) :
    value (row u v) p ≠ 0 := by
  obtain ⟨i,edge⟩ := ed
  obtain ⟨j,f,P,face,vp⟩ := vert
  have no := no_native_vertex C.rows C.regular C.length C.compact C.inBall C.strict edge P face vp
  rw [wall_value]; exact sub_ne_zero.mpr (fun eq => no eq.symm)

omit [Finite I] in
theorem face_hit (C : CellData I) {a b p z : Point} {j : I}
    (h0 : p ∈ facets C.rows j) (h1 : z ∈ facets C.rows j)
    (cross : value (row a b) p * value (row a b) z < 0) :
    (facets C.rows j ∩ bisector a b).Nonempty := by
  let w := affineRow (row a b)
  let x := flat p
  let y := flat z
  have opp : w x * w y < 0 := by
    change affineRow _ _ * affineRow _ _ < 0
    rw [row_at,row_at,mul_mul_mul_comm]
    exact mul_neg_of_neg_of_pos cross (mul_pos (radius_pos _) (radius_pos _))
  let t := w x / (w x-w y)
  have den : w x - w y ≠ 0 := fun e => by rw [sub_eq_zero.mp e] at opp; nlinarith [sq_nonneg (w y)]
  have ht : 0<t ∧ t<1 := by
    rcases mul_neg_iff.mp opp with ⟨h,k⟩|⟨h,k⟩
    · exact ⟨div_pos h (by linarith),(div_lt_one (by linarith)).mpr (by linarith)⟩
    · exact ⟨div_pos_of_neg_of_neg h (by linarith),(div_lt_one_of_neg (by linarith)).mpr (by linarith)⟩
  let m := AffineMap.lineMap x y t
  have line (l : Triple →ᵃ[ℝ] ℝ) : l m=(1-t)*l x+t*l y := by
    rw [show l m = _ from l.apply_lineMap x y t,AffineMap.lineMap_apply_ring]
  have zw : w m=0 := by rw [line]; linarith only [show t*(w x-w y)=w x from div_mul_cancel₀ _ den]
  have inside : m ∈ poly (fun i => affineRow (C.rows i)) := fun i => by
    rw [line]; exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2.le) (h0.1 i))
      (mul_nonpos_of_nonneg_of_nonpos ht.1.le (h1.1 i))
  let g := kleinEquiv.symm ⟨m,C.inBall inside⟩
  have coord : flat g=m := rfl
  have a0 : affineRow (C.rows j) x=0 := h0.2
  have a1 : affineRow (C.rows j) y=0 := h1.2
  refine ⟨g,⟨coord.symm ▸ inside,by rw [coord,line,a0,a1]; ring⟩,?_⟩
  change pairing g a=pairing g b
  change affineRow (row a b) m=0 at zw
  rw [←coord,row_at,wall_value,mul_eq_zero] at zw
  exact (sub_eq_zero.mp (zw.resolve_right (radius_pos _).ne')).symm

/-- If a native edge crosses any native edge bisector, its four-vector
is the defining edge displacement up to sign. The proof constructs a
physical crossing point and uses the complete native belt theorem. -/
theorem crossing_displacement (C : CellData I) {a b u v : Point} (base : Edge C a b) (edge : Edge C u v)
    (cross : value (row a b) u * value (row a b) v < 0) : aligned (delta u v) (delta a b) := by
  obtain ⟨i,base⟩ := base
  obtain ⟨j,ed⟩ := edge
  have quv := C.length _ _ _ ed
  obtain ⟨f,Q,kq,qj,q0,q1⟩ := ed
  have uin : u ∈ facets C.rows j := q0 ▸ qj ▸ Q.vertex_in_body 0
  have vin : v ∈ facets C.rows j := q1 ▸ qj ▸ Q.vertex_in_body 1
  obtain ⟨r,t,reach,g,P,k,pj,p0,p1⟩ := (regular_cut_facets C.rows C.regular C.length C.compact
    C.inBall C.strict base).mp (face_hit C uin vin cross)
  have d : 1<order f := by rcases kq with rfl|rfl <;> decide
  have same : Q.body = P.body := qj.trans pj.symm
  have vu : u∈P.vertices := P.peaks.mp (same ▸ q0 ▸ Q.peak_point ⟨0,by omega⟩)
  have vv : v∈P.vertices := P.peaks.mp (same ▸ q1 ▸ Q.peak_point ⟨1,d⟩)
  obtain ⟨idx,hit⟩ := vu
  let n : ℤ := idx.val
  let R := shifted P n
  have rb : R.body = facets C.rows j := (shifted_body P n).trans pj
  have at0 : R.vertex 0=u := by simpa [R,shifted,n,CyclicPolygon.point] using hit
  have rightV : v ∈ R.vertices := R.peaks.mp ((shifted_body P n).symm ▸ P.peaks.mpr vv)
  obtain ⟨idx2,hv⟩ := rightV
  have rootLen := C.length j _ _ ⟨g,R,k,rb,rfl,rfl⟩
  have eq : pairing (R.vertex 0) (R.point idx2)=pairing (R.vertex 0) (R.vertex 1) := by rw [rootLen,at0,hv,quv]
  have align : aligned (delta (P.vertex 0) (P.vertex 1)) (delta a b) := by rw [p0,p1]; exact reach_normal reach
  have sign := (product_eq align u v).trans_lt cross
  change value _ u * value _ v < 0 at sign
  apply trans_aligned _ align
  have first : P.vertex n=u := hit
  rcases adjacent_chord R k idx2 eq with fwd|rev
  · have last : P.vertex (n+1)=v := fwd.symm.trans hv
    rw [←first,←last] at sign ⊢
    exact crossed_side P k n sign
  · have before : P.vertex (n-1)=v := rev.symm.trans hv
    have step := crossed_side P k (n-1) (by rwa [sub_add_cancel,before,first,mul_comm])
    rw [sub_add_cancel,before,first] at step
    have neg : delta u v = -delta v u := by unfold delta; abel
    exact trans_aligned (Or.inr neg) step

theorem vertices_finite (C : CellData I) : {p | Vertex C p}.Finite := by
  choose f Q k face using C.regular
  apply (finite_iUnion (fun i => Set.finite_range (Q i).point)).subset
  rintro p ⟨i,g,P,pi,hp⟩
  exact mem_iUnion.mpr ⟨i,(Q i).peaks.mp ((pi.trans (face i).symm) ▸ P.peaks.mpr hp)⟩

def key (a b : Point) : Set R4 := {delta a b,-delta a b}
abbrev Walls (C : CellData I) := {w : Set R4 // ∃ a b, Edge C a b ∧ key a b=w}

instance (C : CellData I) : Finite (Walls C) := by
  have finite := ((vertices_finite C).prod (vertices_finite C)).image (fun p => key p.1 p.2)
  apply Set.Finite.to_subtype (finite.subset ?_)
  rintro x ⟨a,b,ed,rfl⟩
  exact ⟨(a,b),edge_vertices ed,rfl⟩

private def baseEdge (C : CellData I) (w : Walls C) : Point × Point :=
  (w.property.choose,w.property.choose_spec.choose)
omit [Finite I] in
private theorem base_spec (C : CellData I) (w : Walls C) :
    Edge C (baseEdge C w).1 (baseEdge C w).2 ∧ key (baseEdge C w).1 (baseEdge C w).2=w.val :=
  w.property.choose_spec.choose_spec

def normal (C : CellData I) (w : Walls C) := delta (baseEdge C w).1 (baseEdge C w).2
/-- A facet touched by an intrinsic wall contains a named side whose
future-unit displacement is the wall's normal, up to orientation. -/
theorem measured_facet_wall (C : CellData I) (w : Walls C) {i : I} {p : Point}
    (onFace : p ∈ facets C.rows i) (onWall : Projective.form (normal C w) (unitLift p)=0) :
    ∃ f, ∃ P : CyclicPolygon f, even f ∧ P.body=facets C.rows i ∧
      aligned (delta (P.vertex 0) (P.vertex 1)) (normal C w) := by
  obtain ⟨j,named⟩ := (base_spec C w).1
  have e := onWall
  change value (row _ _) p = 0 at e
  rw [wall_value, sub_eq_zero] at e
  obtain ⟨a,b,reach,f,P,k,face,first,last⟩ :=
    (regular_cut_facets C.rows C.regular C.length C.compact C.inBall C.strict named).mp
      ⟨p,onFace,e.symm⟩
  exact ⟨f,P,k,face,first ▸ last ▸ reach_normal reach⟩

def probe (C : CellData I) (w : Walls C) (p : Point) := value (row (baseEdge C w).1 (baseEdge C w).2) p
def contribution (C : CellData I) (w : Walls C) (p : Point) : R4 :=
  (if probe C w p < 0 then (1/2 : ℝ) else -(1/2 : ℝ)) • normal C w

def wallOf (C : CellData I) {a b} (ed : Edge C a b) : Walls C := ⟨key a b,a,b,ed,rfl⟩

private theorem key_eq {a b u v : Point} (h : aligned (delta a b) (delta u v)) : key a b=key u v := by
  rcases h with h|h
  · simp [key,h]
  · ext x; simp [key,h,or_comm]

private theorem same_sign (C : CellData I) {u v} (ed : Edge C u v) {w : Walls C}
    (other : w ≠ wallOf C ed) : probe C w u < 0 ↔ probe C w v < 0 := by
  have vo := edge_vertices ed
  have a := wall_off_vertices C (base_spec C w).1 vo.1
  have b := wall_off_vertices C (base_spec C w).1 vo.2
  change probe C w u ≠ 0 at a
  change probe C w v ≠ 0 at b
  have cannot (h : probe C w u*probe C w v<0) : False := by
    have eq := key_eq (crossing_displacement C (base_spec C w).1 ed h)
    exact other (Subtype.ext ((base_spec C w).2.symm.trans eq.symm))
  constructor
  · intro neg; by_contra! n; exact cannot (mul_neg_of_neg_of_pos neg (lt_of_le_of_ne n b.symm))
  · intro neg; by_contra! n; exact cannot (mul_neg_of_pos_of_neg (lt_of_le_of_ne n a.symm) neg)

omit [Finite I] in
private theorem on_edge (C : CellData I) {u v} (ed : Edge C u v) :
    contribution C (wallOf C ed) v-contribution C (wallOf C ed) u=delta u v := by
  let w := wallOf C ed
  have hu : value (row u v) u>0 := by
    obtain ⟨i,f,P,k,face,rfl,rfl⟩ := ed
    rw [wall_value,pair_self]; exact sub_pos.mpr (edge_strict P k)
  have hv : value (row u v) v<0 := by
    rw [wall_value,pair_self,pair_sym v u]
    rw [wall_value,pair_self] at hu; linarith
  have mem : normal C w ∈ key u v := by
    change normal C w ∈ w.val
    rw [←(base_spec C w).2]
    simp [normal,key]
  change normal C w=delta u v ∨ normal C w= -delta u v at mem
  change contribution C w v-contribution C w u=_
  rcases mem with dir|dir
  · have eq (p : Point) : probe C w p=value (row u v) p := by
      change delta (baseEdge C w).1 (baseEdge C w).2=_ at dir
      simp [probe,value,evalRow,row,dir,linear]
    rw [contribution,contribution,eq,eq,if_pos hv,if_neg hu.not_gt,dir,←sub_smul]
    norm_num
  · have eq (p : Point) : probe C w p= -value (row u v) p := by
      change delta (baseEdge C w).1 (baseEdge C w).2=_ at dir
      simp [probe,value,evalRow,row,dir,linear,Finset.sum_neg_distrib]
    rw [contribution,contribution,eq,eq,if_neg (by linarith),if_pos (by linarith),dir,←sub_smul]
    norm_num

/-- Sum of one oriented half-displacement per intrinsic unoriented wall. -/
def signedSum (C : CellData I) (p : Point) : R4 := by
  letI := Fintype.ofFinite (Walls C)
  exact ∑ w : Walls C, contribution C w p

theorem edge_increment (C : CellData I) {u v} (ed : Edge C u v) :
    signedSum C v-signedSum C u=unitLift v-unitLift u := by
  classical
  letI := Fintype.ofFinite (Walls C)
  change (∑ w : Walls C, contribution C w v)-(∑ w : Walls C, contribution C w u)=delta u v
  rw [←Finset.sum_sub_distrib,Finset.sum_eq_single (wallOf C ed)]
  · exact on_edge C ed
  · intro w _ other
    have eq := propext (same_sign C ed other)
    simp [contribution,eq]
  · simp

/-- The native boundary sites agree with the intrinsic signed wall sum
along every edge path. The anchor is an actual native vertex lift. -/
theorem boundary_sites (C : CellData I) {anchor p}
    (path : Relation.ReflTransGen (Edge C) anchor p) :
    unitLift p = unitLift anchor + (signedSum C p - signedSum C anchor) := by
  induction path with
  | refl => simp
  | tail path edge ih =>
    have step := edge_increment C edge
    rw [←sub_eq_zero] at step ih ⊢
    linear_combination (norm := abel) -step + ih

end
end SquareHex.NativeSites
#print axioms SquareHex.NativeSites.wall_off_vertices
#print axioms SquareHex.NativeSites.crossing_displacement
#print axioms SquareHex.NativeSites.vertices_finite
#print axioms SquareHex.NativeSites.edge_increment
#print axioms SquareHex.NativeSites.boundary_sites
