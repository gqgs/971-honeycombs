import CanonicalMixedNativeRegistration

/-! A convex measured native cell is the union of its marked physical
gallery component. At points of its interior every incident tetrahedron
belongs to the same native body. This proves the required connectivity
without a combinatorial grouping or prescribed group identifier. -/
namespace SquareHex.MixedMoves.Canonical
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites
open KleinFans Template Internal Marked FreeInventory.Variable.Polygon
noncomputable section
variable {I : Type*} {b : Bool} {P : I→MeasuredCell}

def carrier (P : I→MeasuredCell) (i : I) := nativeBody (P i).native
def Own (i : I) (x : Frames b P) := solidAt b x.val∈(P i).pieces
def InteriorSeparated (P : I→MeasuredCell) := ∀ i j,(P i).body≠(P j).body →
  Disjoint (interior (carrier P i)) (interior (carrier P j))

private theorem eq_pieces {i j : I} (h : (P i).body=(P j).body) : (P i).pieces=(P j).pieces := by
  have id : Motion.id.toEquiv '' (P i).body=(P j).body := (image_id _).trans h
  simpa [Motion.id] using (group_motion_iff _ _ _).mp id

theorem within_carrier {i : I} {x : Frames b P} (own : Own i x) : regionOf b x.val⊆carrier P i := by
  intro z mem
  obtain ⟨p,_,rfl⟩ := (chamber b x.val).flat_body.ge mem
  have m : p∈solidAt b x.val := (prototype_union x.val p).mpr ⟨_,rfl,mem⟩
  change p∈(P i).body
  exact (P i).union_pieces ▸ (show p∈⋃₀ (P i).pieces from ⟨_,own,m⟩)

theorem interior_owner (sep : InteriorSeparated P) {i : I} {x : Frames b P} {p : Triple}
    (inside : p∈interior (carrier P i)) (touch : p∈regionOf b x.val) : Own i x := by
  obtain ⟨j,hj⟩ := x.property
  have sub := within_carrier (i:=j) (x:=x) hj
  have dense := (chamber b x.val).section_convex.closure_interior_eq_closure_of_nonempty_interior (chamber b x.val).full
  have close : p∈closure (interior (regionOf b x.val)) := dense.symm ▸ subset_closure touch
  obtain ⟨q,qi,qx⟩ := mem_closure_iff.mp close _ isOpen_interior inside
  have same : (P j).body=(P i).body := by
    by_contra ne
    exact Set.disjoint_left.mp (sep j i ne) (interior_mono sub qx) qi
  unfold Own
  exact eq_pieces same ▸ hj

def PhysicalStep (h : FaceIncidence b P) (x y : Frames b P) :=
  ∃ r,neighbor h x r=y ∧ (r≠3 ∨ bit h (state x)=true)
def MarkedWalk (h : FaceIncidence b P) := Relation.ReflTransGen (PhysicalStep h)

private theorem stay_internal (h : FaceIncidence b P) (x : Frames b P) (r : I4) (ne : r≠3) :
    solidAt b (neighbor h x r).val=solidAt b x.val := by
  obtain ⟨e,src,rk,body⟩ := inside_solid (b:=b) x.val r ne
  have same := (unique_move h x r).unique (chosen h x r) (show Candidate x r e from ⟨src,rk,body.symm ▸ x.property⟩)
  change solidAt b (advance b x.val (moveCode h x r))=_
  rw [same,body]

theorem marked_owns (h : FaceIncidence b P) (sep : InteriorSeparated P) {i : I} {x y : Frames b P}
    (start : Own i x) (path : MarkedWalk h x y) : Own i y := by
  induction path with
  | refl => exact start
  | tail _ e ih =>
    obtain ⟨r,rfl,cond⟩ := e
    rcases cond with ne|on
    · simpa only [Own,stay_internal h _ _ ne] using ih
    · by_cases ne : r=3
      · subst r
        obtain ⟨j,old,now⟩ := (bit_iff ..).mp on
        obtain ⟨p,inside⟩ := (chamber b _).full
        have same : (P j).body=(P i).body := by
          by_contra diff
          exact Set.disjoint_left.mp (sep j i diff) (interior_mono (within_carrier old) inside)
            (interior_mono (within_carrier ih) inside)
        unfold Own
        exact eq_pieces same ▸ now
      · simpa only [Own,stay_internal h _ _ ne] using ih

def markedRegion (h : FaceIncidence b P) (x : Frames b P) := ⋃ y∈{z | MarkedWalk h x z},regionOf b y.val

theorem owner_component (h : FaceIncidence b P) (loc : CompactIncidence b P) (sep : InteriorSeparated P)
    (i : I) (x : Frames b P) (start : Own i x) : markedRegion h x=carrier P i := by
  let K := carrier P i
  let S := {y : Frames b P | MarkedWalk h x y}
  let B := markedRegion h x
  have sub (y : Frames b P) (hy : y∈S) : regionOf b y.val⊆K := within_carrier (marked_owns h sep start hy)
  have small : S.Finite := (loc K (P i).native.compact (P i).native.inBall).subset (by
    intro y hy; obtain ⟨q,inner⟩ := (chamber b y.val).full; exact ⟨q,interior_subset inner,sub y hy (interior_subset inner)⟩)
  have closed : IsClosed B := small.isClosed_biUnion (fun y _=>by
    change IsClosed (cut (chamber b y.val).ray)
    rw [(chamber b y.val).section_hull]; exact (finite_range _).isCompact_convexHull.isClosed)
  have belongs : B⊆K := by
    intro z m; obtain ⟨y,path,hy⟩ := mem_iUnion₂.mp m; exact sub y path hy
  have inner : interior K ∩ B ⊆ interior B := by
    rintro p ⟨ip,m⟩
    obtain ⟨a,ha,mem⟩ := mem_iUnion₂.mp m
    apply closed_star_neighborhood h loc (S:=S) a ha mem
    intro t ht _ r inp
    by_cases outer : r=3
    · subst r
      exact ht.tail ⟨3,rfl,Or.inr ((bit_iff ..).mpr ⟨i,marked_owns h sep start ht,interior_owner sep ip inp⟩)⟩
    · exact ht.tail ⟨r,rfl,Or.inl outer⟩
  obtain ⟨o,om⟩ := (chamber b x.val).full
  have first : regionOf b x.val⊆B := fun _ m=>mem_iUnion₂.mpr ⟨x,Relation.ReflTransGen.refl,m⟩
  have pre := (nativeConvex (P i).native).interior.isPreconnected
  have inside : interior K⊆interior B := pre.subset_left_of_subset_union isOpen_interior closed.isOpen_compl
    (Set.disjoint_left.mpr (fun _ v w=>w (interior_subset v))) (by
      intro p hp; by_cases m : p∈B
      · exact Or.inl (inner ⟨hp,m⟩)
      · exact Or.inr m) ⟨o,interior_mono (within_carrier start) om,interior_mono first om⟩
  have dense := (nativeConvex (P i).native).closure_interior_eq_closure_of_nonempty_interior
    ⟨o,interior_mono (within_carrier start) om⟩
  exact belongs.antisymm (fun _ hk=>closure_minimal (inside.trans interior_subset) closed (dense.symm ▸ subset_closure hk))

end
end SquareHex.MixedMoves.Canonical
#print axioms SquareHex.MixedMoves.Canonical.within_carrier
#print axioms SquareHex.MixedMoves.Canonical.interior_owner
#print axioms SquareHex.MixedMoves.Canonical.marked_owns
#print axioms SquareHex.MixedMoves.Canonical.owner_component
