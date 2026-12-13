import NativeSiteMotions
import KleinDevelopment

/-! Transport of the full-dimensional subdivision uses the ambient
topology as well as the metric. -/
namespace SquareHex.NativeSites
open Set Census Census.Geometry Census.Geometry.Orientation Census.Projective
open FreeInventory.Variable FreeInventory.Variable.Polygon FreeInventory.Klein
open SquareHex.NativeWall SquareHex.NativeBelt SquareHex.Section
noncomputable section

private theorem interior_transport (g : Motion) {S T : Set Triple}
    (sets : ∀ p, flat p∈S ↔ flat (g.toEquiv p)∈T) (p : Point) :
    flat p∈interior S ↔ flat (g.toEquiv p)∈interior T := by
  let e : Point ≃ₜ Point := ⟨g.toEquiv,g.continuous,g.inv.continuous⟩
  have op : IsOpenMap flat := ballOpen.isOpenMap_subtype_val.comp coordinateHomeomorph.isOpenMap
  have a : flat ⁻¹' S=(flat ∘ e) ⁻¹' T := Set.ext sets
  have same : flat ⁻¹' interior S=(flat ∘ e) ⁻¹' interior T := by
    rw [op.preimage_interior_eq_interior_preimage flatContinuous,
      (op.comp e.isOpenMap).preimage_interior_eq_interior_preimage (flatContinuous.comp e.continuous),a]
  exact Set.ext_iff.mp same p

variable {I J : Type*} [Finite I] [Finite J] (C : CellData I) (D : CellData J)

omit [Finite I] [Finite J] in
private theorem vertex_moves {g : Motion} (h : MeasuredMotion C D g) {x : Point} (v : Vertex C x) :
    Vertex D (g.toEquiv x) := by
  obtain ⟨i,f,P,face,pv⟩ := v
  obtain ⟨t,Q,kind,qf⟩ := C.regular i
  have same : P.vertices=Q.vertices := by ext z; rw [←P.peaks,←Q.peaks,face,qf]
  obtain ⟨j,eq⟩ := same ▸ pv
  let R := shifted Q (j.val:ℤ)
  have ed : Edge C x (R.vertex 1) := ⟨i,t,R,kind,(shifted_body _ _).trans qf,by simpa [R,shifted,CyclicPolygon.point] using eq,rfl⟩
  exact (edge_vertices ((h.2 _ _).mp ed)).1

private theorem forward_block {g : Motion} (h : MeasuredMotion C D g) {a : Point} (v : Vertex C a)
    {B} (member : B∈fullBlocks C a) : ∃ T∈fullBlocks D (g.toEquiv a), g.toEquiv '' (flat ⁻¹' B)=flat ⁻¹' T := by
  obtain ⟨full,p,pr,rfl⟩ := member
  have va := vertex_moves C D h v
  let S := physicalSites C a
  let T := physicalSites D (g.toEquiv a)
  have image : g.toEquiv '' S=T := physical_sites_motion C D h v va
  have sets (x : Point) : flat x∈dualBlock S p ↔ flat (g.toEquiv x)∈dualBlock T (g.toEquiv p) :=
    image ▸ dual_motion g (physical_finite C a) x p
  have interiorP := (interior_transport g h.1 p).mp ((strict_inside C _).mpr pr)
  have body := native_dual_inside C v p
  obtain ⟨x,hx⟩ := full
  let z := kleinEquiv.symm ⟨x,C.inBall (body (interior_subset hx))⟩
  refine ⟨_,⟨⟨_,(interior_transport g sets z).mp hx⟩,_,(strict_inside D _).mp interiorP,rfl⟩,?_⟩
  ext y
  obtain ⟨q,rfl⟩ := g.toEquiv.surjective y
  constructor
  · rintro ⟨t,ht,e⟩
    exact (sets q).mp (g.toEquiv.injective e ▸ ht)
  · intro mem; exact ⟨q,(sets q).mpr mem,rfl⟩

/-- All physical block bodies are carried bijectively as a family.
The measured input consists of the bodies and their edges. -/
theorem subdivision_motion {g : Motion} (h : MeasuredMotion C D g) {a : Point} (v : Vertex C a) :
    (fun B=>g.toEquiv '' (flat ⁻¹' B)) '' fullBlocks C a=
      (fun T=>flat ⁻¹' T) '' fullBlocks D (g.toEquiv a) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨B,hb,rfl⟩
    obtain ⟨T,ht,id⟩ := forward_block C D h v hb
    exact ⟨T,ht,id.symm⟩
  · rintro _ ⟨T,ht,rfl⟩
    obtain ⟨B,hb,eq⟩ := forward_block D C (measured_inv C D h) (vertex_moves C D h v) ht
    refine ⟨B,by simpa [Motion.inv] using hb,?_⟩
    change g.toEquiv.symm '' (flat ⁻¹' T)=flat ⁻¹' B at eq
    change g.toEquiv '' (flat ⁻¹' B)=flat ⁻¹' T
    rw [←eq,Equiv.image_symm_image]

def BodyMotion (g : Motion) := ∀ x, flat x∈nativeBody C ↔ flat (g.toEquiv x)∈nativeBody D

omit [Finite I] [Finite J] in
private theorem body_inv {g : Motion} (h : BodyMotion C D g) : BodyMotion D C g.inv := by
  intro p
  simpa only [Motion.inv,Equiv.apply_symm_apply] using (h (g.toEquiv.symm p)).symm

omit [Finite I] [Finite J] in
/-- At an exposed target facet, an image of a true source vertex is
one of the target polygon vertices. This uses extremality of the
whole source body and transport of a finite convex hull. -/
private theorem vertex_on_polygon {g : Motion} (move : BodyMotion C D g) {x : Point}
    (vx : Vertex C x) {j : J} {f} (Q : CyclicPolygon f) (face : Q.body=facets D.rows j)
    (mem : g.toEquiv x∈facets D.rows j) : g.toEquiv x∈Q.vertices := by
  let S := g.toEquiv.symm '' Q.vertices
  have hull : flat x∈convexHull ℝ (flat '' S) := by
    have coord := (flat_facet_hull D Q face) ▸ mem_image_of_mem flat mem
    simpa [S,Motion.inv] using (finite_hull_motion g.inv (finite_range Q.point) (g.toEquiv x)).mp coord
  have sub : convexHull ℝ (flat '' S)⊆nativeBody C := by
    apply convexHull_min _ (nativeConvex C)
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    apply (move _).mpr
    simpa only [Equiv.apply_symm_apply] using (show z∈facets D.rows j from face ▸ hull_contains _ hz).1
  have extreme := native_vertex_extreme C vx
  have e : flat x∈(convexHull ℝ (flat '' S)).extremePoints ℝ :=
    ⟨hull,fun u hu v hv h=>extreme.2 (sub hu) (sub hv) h⟩
  obtain ⟨_,⟨z,hz,rfl⟩,id⟩ := extremePoints_convexHull_subset e
  exact (g.toEquiv.symm_apply_eq.mp (flat_inj id)) ▸ hz

/-- The two image endpoints of any native edge lie among the vertices
of a single target facet. No target facet map is part of the input. -/
private theorem edge_chord {g : Motion} (move : BodyMotion C D g) {u v : Point} (ed : Edge C u v) :
    ∃ j f, ∃ Q : CyclicPolygon f, even f ∧ Q.body=facets D.rows j ∧
      Q.vertex 0=g.toEquiv u ∧ g.toEquiv v∈Q.vertices := by
  obtain ⟨hu,hv⟩ := edge_vertices ed
  obtain ⟨i,f,P,k,face,e₀,e₁⟩ := ed
  have uin : u∈facets C.rows i := e₀ ▸ face ▸ P.vertex_in_body 0
  have vin : v∈facets C.rows i := e₁ ▸ face ▸ P.vertex_in_body 1
  let U := flat (g.toEquiv u)
  let V := flat (g.toEquiv v)
  let m := AffineMap.lineMap U V (1/2:ℝ)
  have seg : m∈segment ℝ U V := by rw [segment_eq_image_lineMap]; exact ⟨1/2,by constructor <;> norm_num,rfl⟩
  let y := kleinEquiv.symm ⟨m,ballConvex.segment_subset (kleinEquiv (g.toEquiv u)).property (kleinEquiv (g.toEquiv v)).property seg⟩
  let x := g.toEquiv.symm y
  have id : flat (g.toEquiv x)=m := congrArg flat (g.toEquiv.apply_symm_apply y)
  have source : flat x∈segment ℝ (flat u) (flat v) := by
    have h := finite_hull_motion g (Set.toFinite ({u,v}:Set Point)) x
    simpa only [image_insert_eq,image_singleton,convexHull_pair,id] using h.mpr (by
      simpa only [image_insert_eq,image_singleton,convexHull_pair,id] using seg)
  have xs : flat x∈nativeBody C := (nativeConvex C).segment_subset uin.1 vin.1 source
  have on : affineRow (C.rows i) (flat x)=0 := ((convex_singleton (0:ℝ)).affine_preimage (affineRow (C.rows i))).segment_subset uin.2 vin.2 source
  have out : flat (g.toEquiv x)∉interior (nativeBody D) := fun h=>((strict_inside C _).mp ((interior_transport g move x).mpr h) i).ne on
  obtain ⟨j,act⟩ : ∃ j, affineRow (D.rows j) (flat (g.toEquiv x))=0 := by
    by_contra! no
    exact out ((strict_inside D _).mpr (fun j=>((move _).mp xs j).lt_of_ne (no j)))
  let l := affineRow (D.rows j)
  have lm : l m=0 := id ▸ act
  change l (AffineMap.lineMap U V (1/2:ℝ))=0 at lm
  rw [l.apply_lineMap,AffineMap.lineMap_apply_ring] at lm
  have leU : l U≤0 := (move _).mp uin.1 j
  have leV : l V≤0 := (move _).mp vin.1 j
  have yu : g.toEquiv u∈facets D.rows j := ⟨(move _).mp uin.1,by change l U=0; linarith only [lm,leU,leV]⟩
  have yv : g.toEquiv v∈facets D.rows j := ⟨(move _).mp vin.1,by change l V=0; linarith only [lm,leU,leV]⟩
  obtain ⟨t,Q,kind,qf⟩ := D.regular j
  obtain ⟨a,ea⟩ := vertex_on_polygon C D move hu Q qf yu
  let R := shifted Q (a.val:ℤ)
  have rf := (shifted_body Q (a.val:ℤ)).trans qf
  exact ⟨j,t,R,kind,rf,by simpa only [R,shifted,add_zero,CyclicPolygon.point] using ea,vertex_on_polygon C D move hv R rf yv⟩

omit [Finite J] in
private theorem side_le_chord {j : J} {f} (Q : CyclicPolygon f) (kind : even f)
    (face : Q.body=facets D.rows j) (i : Fin (order f)) (ne : Q.vertex 0≠Q.point i) :
    D.edgeCosh≤pairing (Q.vertex 0) (Q.point i) := by
  let F := fun z : ℤ=>pairing (Q.vertex 0) (Q.vertex z)
  have recurrence (z : ℤ) : F (z+3)=(integerStep f:ℝ)*F (z+2)-(integerStep f:ℝ)*F (z+1)+F z := by
    have e := congrArg (lor (unitLift (Q.vertex 0))) (Q.next_lift z)
    simpa only [map_add,map_sub,map_smul,smul_eq_mul,show ∀ x y,lor (unitLift x) (unitLift y)=pairing x y from lift_pair,F] using e
  have zero : F 0=1 := pair_self _
  have first : F 1=D.edgeCosh := D.length _ _ _ ⟨f,Q,kind,face,rfl,rfl⟩
  have back : F (-1)=D.edgeCosh := D.length _ _ _ ⟨f,reversePoly Q,kind,(reverse_body Q).trans face,by simp [reversePoly],rfl⟩
  have pos : 1<D.edgeCosh := first ▸ (show 1<F 1 from edge_strict Q kind)
  have s := recurrence (-1); have t := recurrence 0; have u := recurrence 1; have v := recurrence 2
  change D.edgeCosh≤F i.val
  rcases kind with rfl|rfl
  · norm_num [integerStep] at s t
    fin_cases i <;> first | exact (ne rfl).elim | (norm_num; linarith only [s,t,zero,first,back,pos])
  · norm_num [integerStep] at s t u v
    fin_cases i <;> first | exact (ne rfl).elim | (norm_num; linarith only [s,t,u,v,zero,first,back,pos])

private theorem metric_le {g : Motion} (h : BodyMotion C D g) : D.edgeCosh≤C.edgeCosh := by
  obtain ⟨x,i,f,P,pf,vx⟩ := vertex_exists C
  obtain ⟨t,Q,kind,face⟩ := C.regular i
  have ed : Edge C (Q.vertex 0) (Q.vertex 1) := ⟨i,t,Q,kind,face,rfl,rfl⟩
  obtain ⟨j,s,R,kr,rf,one,⟨k,two⟩⟩ := edge_chord C D h ed
  have ne : R.vertex 0≠R.point k := fun e=>endpoints_distinct Q kind (g.toEquiv.injective (one.symm.trans (e.trans two)))
  have le := side_le_chord D R kr rf k ne
  rw [one,two,pairing_motion,C.length i _ _ ⟨t,Q,kind,face,rfl,rfl⟩] at le
  exact le

private theorem edge_forwards {g : Motion} (h : BodyMotion C D g) (metric : C.edgeCosh=D.edgeCosh)
    {u v : Point} (ed : Edge C u v) : Edge D (g.toEquiv u) (g.toEquiv v) := by
  obtain ⟨j,f,Q,k,face,first,⟨s,eq⟩⟩ := edge_chord C D h ed
  obtain ⟨i,source⟩ := ed
  have chord : pairing (Q.vertex 0) (Q.point s)=pairing (Q.vertex 0) (Q.vertex 1) := by
    rw [D.length j _ _ ⟨f,Q,k,face,rfl,rfl⟩,first,eq,pairing_motion,C.length i _ _ source,metric]
  rcases adjacent_chord Q k s chord with le|ri
  · exact ⟨j,f,Q,k,face,first,le.symm.trans eq⟩
  · exact ⟨j,f,reversePoly Q,k,(reverse_body Q).trans face,by simpa [reversePoly] using first,ri.symm.trans eq⟩

/-- A motion of the two physical bodies automatically preserves the
common edge length and both directions of the measured edge relation. -/
theorem body_recovers_edges {g : Motion} (h : BodyMotion C D g) : C.edgeCosh=D.edgeCosh ∧ MeasuredMotion C D g := by
  have inv := body_inv C D h
  have eq := le_antisymm (metric_le D C inv) (metric_le C D h)
  refine ⟨eq,h,fun u v=>⟨edge_forwards C D h eq,?_⟩⟩
  intro ed
  simpa only [Motion.inv,Equiv.symm_apply_apply] using edge_forwards D C inv eq.symm ed

/-- Unmarked body congruence alone determines the actual family of
recovered full-dimensional bodies, in either orientation. -/
theorem intrinsic_subdivision_motion {g : Motion} (h : BodyMotion C D g) {a : Point} (v : Vertex C a) :
    (fun B=>g.toEquiv '' (flat ⁻¹' B)) '' fullBlocks C a=
      (fun T=>flat ⁻¹' T) '' fullBlocks D (g.toEquiv a) :=
  subdivision_motion C D (body_recovers_edges C D h).2 v

end
end SquareHex.NativeSites
#print axioms SquareHex.NativeSites.subdivision_motion

/-- info: 'SquareHex.NativeSites.intrinsic_subdivision_motion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SquareHex.NativeSites.intrinsic_subdivision_motion
