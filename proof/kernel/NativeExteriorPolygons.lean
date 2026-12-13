import NativeDualPartition
import NativeNeighborReflections

/-! Whole native polygons occur on the exterior of the physical dual
partition. The given circumcenter is in the true facet, and cannot lie
in a proper exposed subface of its polygon. -/
namespace SquareHex.NativeSites
open Set Census Census.Geometry Census.Geometry.Orientation Census.Projective
open FreeInventory.Variable FreeInventory.Variable.Polygon SquareHex.NativeWall SquareHex.NativeBelt SquareHex.Section
noncomputable section

theorem antipodal_lifts {f} (P : CyclicPolygon f) (kind : even f) (i : ℤ) :
    unitLift (P.vertex i)+unitLift (P.vertex (i+halfOrder f))=(2*P.radial) • unitLift P.center := by
  let u := unitLift (P.vertex i)
  let v := unitLift (P.vertex (i+halfOrder f))
  let o := unitLift P.center
  let d := u+v-(2*P.radial) • o
  have unit (p : Point) : lor (unitLift p) (unitLift p)=1 := (lift_pair p p).trans (pair_self p)
  have ou : lor o u=P.radial := (lift_pair _ _).trans (P.circum i)
  have ov : lor o v=P.radial := (lift_pair _ _).trans (P.circum _)
  have chord : lor u v=2*P.radial^2-1 := by
    rw [show lor u v=pairing (P.vertex i) (P.vertex (i+halfOrder f)) from lift_pair _ _,P.chord]
    rw [show i+halfOrder f-i=halfOrder f by omega]
    rcases kind with rfl|rfl <;> norm_num [halfOrder,sides] <;>
      rw [show 2*Real.pi*_/ _=Real.pi by ring,Real.cos_pi] <;> ring
  have atL (w : R4) : lor w d=lor w u+lor w v-2*P.radial*lor w o := by
    dsimp only [d]; rw [map_sub,map_add,map_smul,smul_eq_mul]
  have od : lor o d=0 := by rw [atL,ou,ov,show lor o o=1 from unit _]; ring
  have ud : lor u d=0 := by rw [atL,show lor u u=1 from unit _,chord,lor_comm u o,ou]; ring
  have vd : lor v d=0 := by rw [atL,show lor v v=1 from unit _,lor_comm v u,chord,lor_comm v o,ov]; ring
  have dd : lor d d=0 := by rw [atL,lor_comm d u,lor_comm d v,lor_comm d o,od,ud,vd]; ring
  exact sub_eq_zero.mp (null_tangent P.center ((lor_comm d o).trans od) dd)

variable {I : Type*} [Finite I] (C : CellData I)

omit [Finite I] in
private theorem facet_vertex {i : I} {f} (P : CyclicPolygon f) (face : P.body=facets C.rows i)
    {v : Point} (hv : Vertex C v) (onFace : v∈facets C.rows i) : v∈P.vertices := by
  obtain ⟨j,g,Q,qf,mem⟩ := hv
  exact vertex_transfer Q P qf face (Q.peaks.mpr mem) (face.symm ▸ onFace)

omit [Finite I] in
theorem center_in_facet {i : I} {f} (P : CyclicPolygon f) (kind : even f)
    (face : P.body=facets C.rows i) : P.center∈facets C.rows i := by
  have mem (j : ℤ) : P.vertex j∈facets C.rows i := face ▸ P.vertex_in_body j
  have target (j : I) := congrArg (evalRow (C.rows j)) (antipodal_lifts P kind 0)
  simp only [map_add,map_smul,smul_eq_mul] at target
  have pos : 0<2*P.radial := by linarith [P.nontrivial]
  have side (j : I) (t : ℤ) : evalRow (C.rows j) (unitLift (P.vertex t))≤0 := by
    have h := (mem t).1 j
    rw [row_at] at h
    exact nonpos_of_mul_nonpos_left h (radius_pos _)
  constructor
  · intro j; rw [row_at]; apply mul_nonpos_of_nonpos_of_nonneg _ (radius_pos _).le
    apply nonpos_of_mul_nonpos_right _ pos
    unfold value; rw [←target]; exact add_nonpos (side j _) (side j _)
  · have z (t : ℤ) : evalRow (C.rows i) (unitLift (P.vertex t))=0 := by
      have v := (mem t).2
      rw [row_at,mul_eq_zero] at v
      exact v.resolve_right (radius_pos _).ne'
    have v := target i
    rw [z,z,add_zero,eq_comm,mul_eq_zero] at v
    rw [row_at]; exact mul_eq_zero_of_left (v.resolve_left pos.ne') _

theorem facet_nearest_exact {a : Point} (base : Vertex C a) {i : I} {f} (P : CyclicPolygon f) (kind : even f)
    (face : P.body=facets C.rows i) : nearestSet (physicalSites C a) P.center=P.vertices := by
  have pc := center_in_facet C P kind face
  obtain ⟨v,vb,vf,cv⟩ := facet_shell_nonempty C pc
  have vn := (metric_incident C base pc.1 ⟨_,actual_chamber C vb⟩ (actual_site C base vb)).1 cv
  have distance {r : Point} (rvert : r∈P.vertices) : pairing P.center r=P.radial := by
    obtain ⟨j,rfl⟩ := rvert; exact P.circum _
  ext q
  constructor
  · intro h
    obtain ⟨s,ok,lift⟩ := h.1
    have inc := (metric_incident C base pc.1 ok lift).2 h
    obtain ⟨w,wb,_,sites⟩ := closure_boundary_site C base ok pc inc
    have eq := unitLift_inj (sites.symm.trans lift)
    exact facet_vertex C P face (eq ▸ wb) (shell_on_facet C base pc h)
  · intro hv
    have qb : Vertex C q := ⟨i,f,P,face,hv⟩
    refine ⟨⟨signAt C q,⟨_,actual_chamber C qb⟩,actual_site C base qb⟩,fun r hr => ?_⟩
    rw [distance hv,←distance (facet_vertex C P face vb vf)]
    exact vn.2 _ hr

omit [Finite I] in
theorem flat_facet_hull {i : I} {f} (P : CyclicPolygon f) (face : P.body=facets C.rows i) :
    flat '' facets C.rows i=convexHull ℝ (flat '' P.vertices) := by
  let M := facets C.rows i
  have repr : flat '' M=nativeBody C ∩ {x | affineRow (C.rows i) x=0} := by
    ext x; constructor
    · rintro ⟨v,hv,rfl⟩; exact hv
    · rintro ⟨k,z⟩; exact ⟨kleinEquiv.symm ⟨x,C.inBall k⟩,⟨k,z⟩,rfl⟩
  apply Set.Subset.antisymm
  · rintro x ⟨v,mem,rfl⟩
    by_contra outside
    obtain ⟨L,b,sup,strict⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
      ((Set.finite_range P.point).image flat).isCompact_convexHull.isClosed outside
    let e1 : Triple := (1,0,0)
    let e2 : Triple := (0,1,0)
    let e3 : Triple := (0,0,1)
    let row := four (L e1) (L e2) (L e3) (-b)
    have id (x : Triple) : affineRow row x=L x-b := by
      have e : x=x.1 • e1+x.2.1 • e2+x.2.2 • e3 := by ext <;> simp [e1,e2,e3]
      have en := congrArg L e
      simp only [map_add,map_smul,smul_eq_mul] at en
      dsimp [affineRow,row,four]; linarith only [en]
    have hypothesis := (hull_by_value P.vertices v).1 (show v∈P.body from face.symm ▸ mem) row (fun w hw => by
      have le := (sup _ (subset_convexHull ℝ _ (mem_image_of_mem flat hw))).le
      have e := id (flat w); rw [row_at] at e
      exact nonpos_of_mul_nonpos_left (e.symm ▸ sub_nonpos.mpr le) (radius_pos _))
    have e := id (flat v); rw [row_at] at e
    linarith only [strict,e,mul_nonpos_of_nonpos_of_nonneg hypothesis (radius_pos v).le]
  · apply convexHull_min (Set.image_mono (fun v hv => face ▸ hull_contains P.vertices hv))
    rw [show flat '' facets C.rows i= _ from repr]
    exact (nativeConvex C).inter ((convex_singleton (0:ℝ)).affine_preimage (affineRow (C.rows i)))

theorem measured_facet_block {a : Point} (base : Vertex C a) {i : I} {f} (P : CyclicPolygon f) (k : even f)
    (face : P.body=facets C.rows i) : dualBlock (physicalSites C a) P.center=flat '' facets C.rows i := by
  rw [dualBlock,facet_nearest_exact C base P k face,flat_facet_hull C P face]

private theorem affine_rep (l : Triple →ᵃ[ℝ] ℝ) : ∃ r : R4, affineRow r=l := by
  let x : Triple := (1,0,0)
  let y : Triple := (0,1,0)
  let z : Triple := (0,0,1)
  refine ⟨four (l.linear x) (l.linear y) (l.linear z) (l 0),?_⟩
  ext v
  have e : v=v.1 • x+v.2.1 • y+v.2.2 • z := by ext <;> simp [x,y,z]
  have lin := congrArg l.linear e
  simp only [map_add,map_smul,smul_eq_mul] at lin
  have val : l v=l.linear v+l 0 := congrFun l.decomp v
  dsimp [affineRow,four]; linarith only [lin,val]

/-- At least one full block carries the entire native polygon as its
exposed exterior face. This excludes an exterior facet subdivided into
several smaller polygons. -/
theorem full_exterior_facet {a : Point} (base : Vertex C a) {i : I} {f} (P : CyclicPolygon f) (k : even f)
    (face : P.body=facets C.rows i) : ∃ D∈fullBlocks C a,
      D ∩ {x | affineRow (C.rows i) x=0}=flat '' facets C.rows i := by
  let A := physicalSites C a
  have pc := center_in_facet C P k face
  have cover : flat P.center∈⋃₀ fullBlocks C a := full_dual_cover C base ▸ pc.1
  obtain ⟨D,hd,member⟩ := cover
  obtain ⟨full,q,qr,defD⟩ := hd
  have qk : flat q∈nativeBody C := fun i => (qr i).le
  obtain ⟨s,ok,touch⟩ := chamber_cover C base qk
  obtain ⟨w,wh⟩ := native_future_unit C base ok
  have wn := (metric_incident C base qk ok wh).mp touch
  obtain ⟨s0,ok0,t0⟩ := chamber_cover C base pc.1
  obtain ⟨v,vh⟩ := native_future_unit C base ok0
  have vn := (metric_incident C base pc.1 ok0 vh).mp t0
  obtain ⟨l,le,ge,_,pf,_⟩ := dual_common_face vn wn
  have carrier := measured_facet_block C base P k face
  rw [carrier] at le pf
  rw [←defD] at ge pf
  have atCenter : l (flat P.center)=0 := le_antisymm (ge _ member) (le _ ⟨_,pc,rfl⟩)
  obtain ⟨r,lr⟩ := affine_rep l
  have absVal (z : Point) : l (flat z)=value r z*radius z := by rw [←lr,row_at]
  have vertexNon (j : ℤ) : 0≤value r (P.vertex j) := by
    have h := le _ ⟨_,face ▸ P.vertex_in_body j,rfl⟩
    rw [absVal] at h; exact nonneg_of_mul_nonneg_left h (radius_pos _)
  have c0 : value r P.center=0 := by
    rw [absVal,mul_eq_zero] at atCenter
    exact atCenter.resolve_right (radius_pos _).ne'
  have vanish {z : Point} (zv : z∈P.vertices) : l (flat z)=0 := by
    obtain ⟨j,rfl⟩ := zv
    have e := congrArg (evalRow r) (antipodal_lifts P k (j.val:ℤ))
    simp only [map_add,map_smul,smul_eq_mul] at e
    change value r _+value r _=2*P.radial*value r P.center at e
    rw [c0,mul_zero] at e
    rw [absVal]
    apply mul_eq_zero_of_left
    change value r (P.vertex j.val)=0
    linarith only [e,vertexNon j.val,vertexNon (j.val+halfOrder f)]
  have whole : flat '' facets C.rows i⊆{x | l x=0} := by
    rw [flat_facet_hull C P face]
    apply convexHull_min _ ((convex_singleton (0:ℝ)).affine_preimage l)
    rintro _ ⟨z,h,rfl⟩; exact vanish h
  refine ⟨D,⟨full,q,qr,defD⟩,Set.Subset.antisymm ?_ ?_⟩
  · rintro x ⟨xd,xr⟩
    have kx := native_dual_inside C base q (defD ▸ xd)
    exact ⟨kleinEquiv.symm ⟨x,C.inBall kx⟩,⟨kx,xr⟩,rfl⟩
  · intro x xf
    have mem : x∈flat '' facets C.rows i ∩ D := pf ▸ (show x∈flat '' facets C.rows i ∩ {z | l z=0} from ⟨xf,whole xf⟩)
    obtain ⟨z,hz,rfl⟩ := xf
    exact ⟨mem.2,hz.2⟩

/-- From the physical measured cell alone, obtain anchor-independent
sites, their unique chamber placement, a finite face-to-face polyhedral
partition and a full block carrying each entire exterior facet. -/
theorem physical_subdivision : ∃ a : Point, Vertex C a ∧
    (∀ b, Vertex C b → chamberSite C b=chamberSite C a) ∧
    (∀ s, (chamber C s).Nonempty → ∃! q : Point, chamberSite C a s=unitLift q ∧ flat q∈chamber C s) ∧
    (fullBlocks C a).Finite ∧ ⋃₀ fullBlocks C a=nativeBody C ∧
    (∀ B∈fullBlocks C a, IsCompact B ∧ Convex ℝ B ∧ (interior B).Nonempty ∧
      ∃ sites : Set Point, sites.Finite ∧ B=convexHull ℝ (flat '' sites)) ∧
    (∀ B∈fullBlocks C a, ∀ D∈fullBlocks C a, B≠D → Disjoint (interior B) (interior D) ∧
      ∃ l : Triple →ᵃ[ℝ] ℝ, (∃ x, l x≠0) ∧ (∀ x∈B, 0≤l x) ∧ (∀ x∈D, l x≤0) ∧
        B∩{x | l x=0}=B∩D ∧ D∩{x | l x=0}=B∩D) ∧
    (∀ i, ∃ D∈fullBlocks C a, D ∩ {x | affineRow (C.rows i) x=0}=flat '' facets C.rows i) := by
  classical
  have index : Nonempty I := by
    by_contra empty
    have k : ((1,0,0):Triple)∈nativeBody C := fun i => (empty ⟨i⟩).elim
    have bad := C.inBall k
    norm_num [ball,vec,V.dot] at bad
  obtain ⟨i⟩ := index
  obtain ⟨f,P,k,face⟩ := C.regular i
  let j : Fin (order f) := ⟨0,by rcases k with rfl|rfl <;> decide⟩
  let a := P.point j
  have base : Vertex C a := ⟨i,f,P,face,⟨j,rfl⟩⟩
  refine ⟨a,base,fun b hb => anchor_independent C hb base,fun s hs => native_physical_site C base hs,
    blocks_finite C a,full_dual_cover C base,?_,fun _ hb _ hd ne => full_dual_faces C base hb hd ne,?_⟩
  · rintro _ ⟨inside,p,_,rfl⟩
    let S := nearestSet (physicalSites C a) p
    have finite : S.Finite := (physical_finite C a).subset (fun _ h => h.1)
    exact ⟨(finite.image flat).isCompact_convexHull,convex_convexHull _ _,inside,S,finite,rfl⟩
  · intro i
    obtain ⟨g,Q,kq,qf⟩ := C.regular i
    exact full_exterior_facet C base Q kq qf

end
end SquareHex.NativeSites
#print axioms SquareHex.NativeSites.antipodal_lifts
#print axioms SquareHex.NativeSites.facet_nearest_exact
#print axioms SquareHex.NativeSites.measured_facet_block
#print axioms SquareHex.NativeSites.full_exterior_facet

/-- info: 'SquareHex.NativeSites.physical_subdivision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SquareHex.NativeSites.physical_subdivision
