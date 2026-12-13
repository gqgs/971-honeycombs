import NativeFacetChambers

/-! A strict sign chamber cannot graze the native boundary without
carrying a measured native vertex. We construct an outward direction
parallel to all active walls, including at nonsimple contacts. -/
namespace SquareHex.NativeSites
open Set Census Census.Geometry Census.Geometry.Orientation Census.Projective
open FreeInventory.Variable FreeInventory.Variable.Polygon SquareHex.NativeWall SquareHex.NativeBelt SquareHex.Section
noncomputable section
variable {I : Type*} [Finite I] (C : CellData I)

private def pole (l : R4) (p : Point) : Triple :=
  (l 0+7*l 3*p.val.x,l 1+7*l 3*p.val.y,l 2+7*l 3*p.val.z)

theorem outward_pole {i : I} {p : Point} (hp : p∈facets C.rows i) :
    0 < (affineRow (C.rows i)).linear (pole (C.rows i) p) ∧
    ∀ w : Walls C, wallForm C w (flat p)=0 → (wallForm C w).linear (pole (C.rows i) p)=0 := by
  let l := C.rows i
  let u : V := ⟨l 0,l 1,l 2⟩
  have plane : u.dot p.val + l 3=0 := by
    simpa [u,l,V.dot,affineRow,flat,xyz,add_comm,add_left_comm,add_assoc] using hp.2
  have positive : 0<u.dot u := by
    dsimp [V.dot,u]
    by_contra! bad
    have a : l 0=0 := by nlinarith only [bad,sq_nonneg (l 1),sq_nonneg (l 2),sq_nonneg (l 0)]
    have b : l 1=0 := by nlinarith only [bad,sq_nonneg (l 0),sq_nonneg (l 2),sq_nonneg (l 1)]
    have c : l 2=0 := by nlinarith only [bad,sq_nonneg (l 0),sq_nonneg (l 1),sq_nonneg (l 2)]
    have d : l 3=0 := by simpa [u,V.dot,a,b,c] using plane
    have strict : affineRow l C.interiorPoint < 0 := C.strict i
    simp [affineRow,a,b,c,d] at strict
  have cs : (u.dot p.val)^2 ≤ u.dot u * p.val.dot p.val := by
    unfold V.dot
    nlinarith only [sq_nonneg (u.x*p.val.y-u.y*p.val.x),sq_nonneg (u.x*p.val.z-u.z*p.val.x),
      sq_nonneg (u.y*p.val.z-u.z*p.val.y)]
  constructor
  · have expr : (affineRow l).linear (pole l p)=u.dot u+7*l 3*(u.dot p.val) := by dsimp [affineRow,pole,u,V.dot]; ring
    rw [show C.rows i=l from rfl,expr,show l 3 = -u.dot p.val by linarith only [plane]]
    nlinarith only [cs,mul_pos positive (sub_pos.mpr p.property)]
  · intro w onWall
    rw [wall_measure,neg_eq_zero,mul_eq_zero] at onWall
    have h := common_facet_pole C w hp (onWall.resolve_right (radius_pos _).ne')
    change linear l (normal C w)=0 at h
    have hit := onWall.resolve_right (radius_pos _).ne'
    change lor (normal C w) (unitLift p)=0 at hit
    have score : lor (normal C w) (unitLift p) * radius p = normal C w 3 -
        7*(normal C w 0*p.val.x+normal C w 1*p.val.y+normal C w 2*p.val.z) := by
      simp [lor,evalRow,linear,unitLift,weight,hom,four,Fin.sum_univ_four]
      field_simp [(radius_pos p).ne']; ring
    rw [hit,zero_mul] at score
    simp only [linear,Fin.sum_univ_four] at h
    simp [wallForm,affineRow,pole,weight,show (0:Fin 4)≠3 by decide,
      show (1:Fin 4)≠3 by decide,show (2:Fin 4)≠3 by decide,←show l=C.rows i from rfl]
    linear_combination 7*h + 7*l 3*score

private def cell (C : CellData I) := poly (fun i => affineRow (C.rows i))
omit [Finite I] in
private theorem cell_convex : Convex ℝ (cell C) := by
  have eq : cell C = ⋂ i, {z | affineRow (C.rows i) z ≤ 0} := by ext; simp [cell,poly]
  exact eq ▸ convex_iInter (fun i => (convex_Iic (0:ℝ)).affine_preimage (affineRow (C.rows i)))

/-- A feasible chamber whose closure touches any native facet has a
strict point on some genuine native facet. No simple-incidence
assumption on the contact or local direction choices is used. -/
theorem boundary_strict {s : Walls C → Bool} (feasible : (chamber C s).Nonempty)
    {p : Point} {i : I} (hp : p∈facets C.rows i) (touch : flat p ∈ closure (chamber C s)) :
    ∃ y : Point, ∃ j : I, y∈facets C.rows j ∧ flat y∈chamber C s := by
  classical
  let f (w : Walls C) := SquareHex.Zone.oriented (s w) (wallForm C w)
  let germs : Set Triple := {z | ∀ w, 0<f w z}
  have cv : Convex ℝ germs := by
    have eq : germs = ⋂ w, {z | 0<f w z} := by ext; simp [germs]
    exact eq ▸ convex_iInter (fun w => (convex_Ioi (0:ℝ)).affine_preimage (f w))
  have weak : ∀ w, 0≤f w (flat p) := by
    change flat p ∈ closure (SquareHex.Zone.positive (cell C) f) at touch
    rw [SquareHex.Zone.chamber_closure (P:=cell C) C.compact.isClosed (cell_convex C) f feasible] at touch
    exact touch.2
  let d := pole (C.rows i) p
  obtain ⟨pos,van⟩ := outward_pole C hp
  let q := d + flat p
  have outside : 0<affineRow (C.rows i) q := by
    change 0 < affineRow (C.rows i) (d +ᵥ flat p)
    rw [AffineMap.map_vadd,hp.2]; simpa [d] using pos
  let U : Set Triple := ⋂ w : {w : Walls C // f w (flat p)≠0}, {x | 0<f w.val x}
  have op : IsOpen U := isOpen_iInter_of_finite (fun w => isOpen_lt continuous_const (f w.val).continuous_of_finiteDimensional)
  have mem : flat p ∈ U := mem_iInter.mpr (fun w => (weak w.val).lt_of_ne w.property.symm)
  have cl := segment_subset_closure_openSegment (left_mem_segment ℝ (flat p) q)
  obtain ⟨z,zu,zh⟩ := mem_closure_iff.mp cl U op mem
  obtain ⟨t,ht,rfl⟩ := openSegment_eq_image_lineMap ℝ (flat p) q ▸ zh
  let z := AffineMap.lineMap (flat p) q t
  have ln (b : Triple →ᵃ[ℝ] ℝ) : b z=(1-t)*b (flat p)+t*b q := by
    rw [show b z=_ from b.apply_lineMap _ _ _,AffineMap.lineMap_apply_ring]
  have out : 0 < affineRow (C.rows i) z := by rw [ln,hp.2,mul_zero,zero_add]; exact mul_pos ht.1 outside
  have zw (w) : 0≤f w z := by
    by_cases h : f w (flat p)=0
    · have e : wallForm C w (flat p)=0 := by cases he : s w <;> simpa [f,SquareHex.Zone.oriented,he] using h
      have v := van w e
      have qz : wallForm C w q=0 := by
        change wallForm C w (d +ᵥ flat p)=0; rw [AffineMap.map_vadd,e]; simpa [d] using v
      have fq : f w q=0 := by cases he : s w <;> simp [f,SquareHex.Zone.oriented,he,qz]
      rw [ln,h,fq]; simp
    · exact (mem_iInter.mp zu (⟨w,h⟩ : {w : Walls C // f w (flat p)≠0})).le
  obtain ⟨v,hv⟩ := feasible
  have possible : (SquareHex.Zone.positive (Set.univ : Set Triple) f).Nonempty := ⟨v,mem_univ _,hv.2⟩
  have cz : z ∈ closure (SquareHex.Zone.positive Set.univ f) := by
    rw [SquareHex.Zone.chamber_closure isClosed_univ convex_univ f possible]
    exact ⟨mem_univ _,zw⟩
  obtain ⟨b,bout,bg⟩ := mem_closure_iff.mp cz {x | 0<affineRow (C.rows i) x}
    (isOpen_lt continuous_const (affineRow (C.rows i)).continuous_of_finiteDimensional) out
  by_contra! no
  have cover : germs ⊆ interior (cell C) ∪ (cell C)ᶜ := by
    intro y yg
    by_cases c : y∈cell C
    · left
      have allstrict (j) : affineRow (C.rows j) y < 0 := by
        apply (c j).lt_of_ne
        intro zero
        let pt := kleinEquiv.symm ⟨y,C.inBall c⟩
        exact no pt j ⟨c,zero⟩ ⟨c,yg⟩
      let U : Set Triple := ⋂ j, {x | affineRow (C.rows j) x < 0}
      exact mem_interior.mpr ⟨U,fun t h j => (mem_iInter.mp h j).le,isOpen_iInter_of_finite
        (fun j => isOpen_lt (affineRow (C.rows j)).continuous_of_finiteDimensional continuous_const),mem_iInter.mpr allstrict⟩
    · exact Or.inr c
  rcases cv.isPreconnected.subset_or_subset isOpen_interior C.compact.isClosed.isOpen_compl
    (Set.disjoint_left.mpr (fun _ a => fun b => b (interior_subset a))) cover with hin|hout
  · exact (interior_subset (hin bg.2) i).not_gt bout
  · exact (hout hv.2) hv.1

theorem closure_boundary_site {anchor : Point} (a : Vertex C anchor) {s : Walls C → Bool}
    (feasible : (chamber C s).Nonempty) {p : Point} {i : I}
    (face : p∈facets C.rows i) (touch : flat p∈closure (chamber C s)) :
    ∃ v : Point, Vertex C v ∧ signAt C v=s ∧ chamberSite C anchor s=unitLift v := by
  obtain ⟨y,j,hy,hs⟩ := boundary_strict C feasible face touch
  obtain ⟨v,hv,_,eq,site⟩ := facet_chamber_site C a hy hs
  exact ⟨v,hv,eq,site⟩

end
end SquareHex.NativeSites
#print axioms SquareHex.NativeSites.outward_pole
#print axioms SquareHex.NativeSites.boundary_strict
#print axioms SquareHex.NativeSites.closure_boundary_site
