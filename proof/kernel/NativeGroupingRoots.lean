import NativeSeamMirrors

/-! Intrinsic mirrors of an entire grouping and its supplied pieces.
The inputs concern the physical bodies, their intersections, and their
outer facets. No walls or auxiliary sites are supplied. -/
namespace SquareHex.NativeSites
open Set Census Census.Geometry Census.Geometry.Orientation Census.Projective
open FreeInventory.Variable FreeInventory.Variable.Polygon FreeInventory.Klein
open SquareHex.NativeWall SquareHex.NativeBelt SquareHex.Section
noncomputable section
variable {I A : Type*} {J : A → Type*} [Finite I] [Finite A] [∀ a, Finite (J a)]
variable (C : CellData I) (D : (a : A) → CellData (J a))

structure Grouping : Prop where
  cover : (⋃ a, nativeBody (D a))=nativeBody C
  contacts : ∀ a b, a≠b → ∀ p, flat p∈nativeBody (D a) → flat p∈nativeBody (D b) → Contact (D a) (D b) p
  exterior : ∀ i, ∃ a j, facets C.rows i=facets (D a).rows j

variable (G : Grouping C D)
include G

omit [Finite I] [Finite A] [∀ a, Finite (J a)] in
theorem part_subset (a : A) : nativeBody (D a)⊆nativeBody C :=
  G.cover ▸ subset_iUnion (fun t=>nativeBody (D t)) a

omit [Finite I] in
/-- Once one piece carries a mirror, every piece met along its entire
plane section carries it, including at the exterior boundary. -/
theorem section_continuation {d : R4} {a b : A} {p z : Point}
    (atP : flat p∈nativeBody (D a)) (root : d∈rootsAt (D a) p)
    (atZ : flat z∈nativeBody (D b)) (hit : flat z∈mirrorPlane d) : d∈rootsAt (D b) z := by
  classical
  let T := nativeBody C ∩ mirrorPlane d
  let f := fun a : A=> d∈directions (D a)
  let good := ⋃ a : {a // f a}, nativeBody (D a.val)
  let bad := ⋃ a : {a // ¬f a}, nativeBody (D a.val)
  have cv : Convex ℝ T := (nativeConvex C).inter ((convex_singleton (0:ℝ)).affine_preimage (mirrorForm d))
  have cover : T⊆good∪bad := by
    intro y hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp (G.cover.symm ▸ hy.1)
    by_cases v : f j
    · exact Or.inl (mem_iUnion.mpr ⟨⟨j,v⟩,hj⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j,v⟩,hj⟩)
  refine ⟨?_,(mirror_at _ _).mp hit⟩
  by_contra no
  have first : (T∩good).Nonempty := ⟨flat p,⟨part_subset C D G _ atP,(mirror_at _ _).mpr root.2⟩,
    mem_iUnion.mpr ⟨⟨a,root.1⟩,atP⟩⟩
  have last : (T∩bad).Nonempty := ⟨flat z,⟨part_subset C D G _ atZ,hit⟩,mem_iUnion.mpr ⟨⟨b,no⟩,atZ⟩⟩
  obtain ⟨y,hy,l,r⟩ := isPreconnected_closed_iff.mp cv.isPreconnected good bad
    (isClosed_iUnion_of_finite (fun j=>(D j.val).compact.isClosed))
    (isClosed_iUnion_of_finite (fun j=>(D j.val).compact.isClosed)) cover first last
  obtain ⟨j,hj⟩ := mem_iUnion.mp l
  obtain ⟨k,hk⟩ := mem_iUnion.mp r
  let x := kleinEquiv.symm ⟨y,C.inBall hy.1⟩
  have ne : j.val≠k.val := fun e=>k.property (e ▸ j.property)
  have step := G.contacts _ _ ne x hj hk
  exact k.property (root_across_contact _ _ step (d:=d) ⟨j.property,(mirror_at d x).mp hy.2⟩).1

/-- At every point of every supplied piece, the entire set of active
global signed displacements agrees exactly with its local set. -/
theorem grouping_roots (j : A) {p : Point} (pin : flat p∈nativeBody (D j)) :
    rootsAt C p=rootsAt (D j) p := by
  ext d
  have boundary (h : lor d (unitLift p)=0) : ∃ i, ∃ x : Point, x∈facets C.rows i ∧ flat x∈mirrorPlane d := by
    have v := (mirror_at d p).mpr h
    obtain ⟨i,x,f,q,_⟩ := affine_pencil_contact C (part_subset C D G _ pin) (mirrorForm d) (mirrorForm d) v v
    exact ⟨i,x,f,q⟩
  constructor
  · intro root
    obtain ⟨i,x,hx,on⟩ := boundary root.2
    obtain ⟨a,b,id⟩ := G.exterior i
    have r := root_across_contact C (D a) (.facet i b id hx) (d:=d) ⟨root.1,(mirror_at d x).mp on⟩
    exact section_continuation C D G (id ▸ hx).1 r pin ((mirror_at _ _).mpr root.2)
  · intro root
    obtain ⟨i,x,hx,on⟩ := boundary root.2
    obtain ⟨a,b,id⟩ := G.exterior i
    have r := section_continuation C D G pin root (id ▸ hx).1 on
    exact ⟨(root_across_contact (D a) C (.facet b i id.symm (id ▸ hx)) r).1,root.2⟩

end
end SquareHex.NativeSites
#print axioms SquareHex.NativeSites.section_continuation
#print axioms SquareHex.NativeSites.grouping_roots
