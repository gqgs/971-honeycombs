import E01ReaderPhysicalTransfer

namespace SquareHex.MixedMoves.Marked.NativeWalls.PathVertices
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites
open FreeInventory.Variable.Polygon KleinFans Template Internal Canonical Canonical.Carriers
set_option autoImplicit false
set_option maxHeartbeats 250000
noncomputable section
variable {S : Type*} [Fintype S] {b : Bool} {T : Table S} {s : S} {ok : Valid b T}

/-- An extreme point of any marked union must be the rank-zero corner of
an actual lifted flag. All constituent atoms are present as entire bodies. -/
theorem extreme_corner (packets : ∀ a r,Nonempty (Packet b T a r))
    (m : S→Bool) (x : FlagLabel T s ok) {p : Point} (ep : flat p∈(region m x).extremePoints ℝ) :
    ∃ y : FlagLabel T s ok,corner 0 y=p := by
  obtain ⟨p',⟨y,path,hy⟩,eq⟩:=ep.1
  obtain rfl := flat_inj eq
  let f : Frame := (T.tag y.val.1,y.val.2)
  let C:=Carriers.chain b f
  have inc : flat '' solidAt b f⊆region m x := by
    apply image_mono
    have h : solidAt b f=modeledBody y :=
      send_hull (representation.motion y.val.2) (model_points_finite b (T.tag y.val.1))
    rw [h,←physical_atom packets y]
    exact (atom_subset_group packets m y x).mpr path
  have within:=(domain_label y _).mp hy
  have ee:=inter_extremePoints_subset_extremePoints_of_subset (contains_cut m path) ⟨within,ep⟩
  rw [(atLabel y).section_hull] at ee
  obtain ⟨j,eq⟩:=extremePoints_convexHull_subset ee
  have id : C.corner j=flat p' := (corner_flat j y).trans eq
  have sub : C.carrier j⊆region m x := (Carriers.facet b f j).subset.trans inc
  have ej:=inter_extremePoints_subset_extremePoints_of_subset sub ⟨id ▸ C.inside j,ep⟩
  have single:=C.center j {flat p'} (convex_singleton _) (isExtreme_singleton.mpr ej) id
  exact ⟨y,flat_inj (single (C.nested (show (0:I4)≤j from Fin.zero_le _) (C.inside 0)))⟩

def walkAway (T : Table S) (a : S) : List (Fin 3)→S
  | []=>a
  | r::rs=>walkAway T (T.next a r.succ) rs

omit [Fintype S] in
private theorem lift_away (x : FlagLabel T s ok) (rs : List (Fin 3)) :
    ∃ y : FlagLabel T s ok,y.val.1=walkAway T x.val.1 rs ∧ corner 0 y=corner 0 x := by
  induction rs generalizing x with
  | nil=>exact ⟨x,rfl,rfl⟩
  | cons r rs ih=>
    let z:=(registered b T s ok).cross x r.succ
    obtain ⟨y,hy,mv⟩:=ih z
    exact ⟨y,hy,mv.trans (corner_stay 0 x r.succ (Fin.succ_ne_zero r))⟩

/-- Connecting the quotient states without crossing rank zero suffices for ambient
transitivity on developed rank-zero points, for an arbitrary mark. -/
theorem rank_zero_transitive (m : S→Bool) (a : S) (paths : ∀ k,∃ w,walkAway T k w=a)
    (x y : FlagLabel T s ok) :
    ∃ g : GroupOfMotions,push g (groupFamily T s ok m)=groupFamily T s ok m ∧
      g.val (corner 0 x)=corner 0 y := by
  classical
  obtain ⟨u,iu⟩:=paths x.val.1
  obtain ⟨v,iv⟩:=paths y.val.1
  obtain ⟨c,hc,ic⟩:=lift_away x u
  obtain ⟨d,hd,id⟩:=lift_away y v
  have same : c.val.1=d.val.1 := (hc.trans iu).trans (hd.trans iv).symm
  let ps := Finset.univ.image (fun i : S=>(i,i))
  have cert : shortChecks T T m m c.val.1 d.val.1 ps := by
    refine ⟨?_,?_⟩
    · exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,Prod.ext rfl same⟩
    · intro z hz
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hz
      exact ⟨rfl,fun r=>Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩
  let g:=rootMotion c d
  refine ⟨g,short_transports_unions m m c d cert,?_⟩
  rw [←ic,←id]
  change (representation.motion (g*c.val.2)).toEquiv (sourcePoint b (T.tag c.val.1) 0)=_
  rw [show g*c.val.2=d.val.2 by simp [g,rootMotion],same]
  rfl

theorem extreme_transitive (packets : ∀ a r,Nonempty (Packet b T a r)) (m : S→Bool)
    (a : S) (paths : ∀ k,∃ w,walkAway T k w=a) {p z : Point}
    (hp : ∃ x : FlagLabel T s ok,flat p∈(region m x).extremePoints ℝ)
    (hz : ∃ y : FlagLabel T s ok,flat z∈(region m y).extremePoints ℝ) :
    ∃ g : GroupOfMotions,push g (bodyFamily (region (s:=s) (ok:=ok) m))=
      bodyFamily (region (s:=s) (ok:=ok) m) ∧ g.val p=z := by
  obtain ⟨x,hx⟩:=hp; obtain ⟨y,hy⟩:=hz
  obtain ⟨xx,rfl⟩:=extreme_corner packets m x hx
  obtain ⟨yy,rfl⟩:=extreme_corner packets m y hy
  have fam : bodyFamily (region (s:=s) (ok:=ok) m)=groupFamily T s ok m := by
    apply congrArg range
    funext t
    exact flat_inj.preimage_image _
  rw [fam]
  exact rank_zero_transitive m a paths xx yy
end
end SquareHex.MixedMoves.Marked.NativeWalls.PathVertices

namespace SquareHex.MixedMoves.Marked.NativeWalls.E01
open Set Census Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites SquareHex.NativeSites.Physical Canonical
open FreeInventory.Variable.Polygon SquareHex.NativeWall SquareHex.NativeBelt PathVertices
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 300000
private def routes : Array (List (Fin 3)) := #[[],[2],[1,2],[2,1,2],[1,2,1,2],[0,1,2],[2,0,1,2],[1,2,0,1,2],[2,1,2,0,1,2],[1,2,1,2,0,1,2],[2,1,2,1,2,0,1,2],[0,1,2,1,2],[0,1,2,0,1,2],[2,0,1,2,0,1,2],[1,2,0,1,2,0,1,2],[2,1,2,0,1,2,0,1,2],[1,2,1,2,0,1,2,0,1,2],[0,1,2,1,2,0,1,2],[2,0,1,2,1,2,0,1,2],[0,1,2,0,1,2,0,1,2],[2,0,1,2,0,1,2,0,1,2],[1,2,0,1,2,1,2,0,1,2],[2,1,2,0,1,2,1,2,0,1,2],[1,2,0,1,2,0,1,2,0,1,2],[2,1,2,0,1,2,0,1,2,0,1,2],[1,2,1,2,0,1,2,1,2,0,1,2],[1,2,1,2,0,1,2,0,1,2,0,1,2],[0,1,2,1,2,0,1,2,0,1,2],[0,1,2,0,1,2,0,1,2,0,1,2],[2,0,1,2,0,1,2,0,1,2,0,1,2],[1,2,0,1,2,0,1,2,0,1,2,0,1,2],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[1,2,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[0,1,2,1,2,0,1,2,1,2,0,1,2],[0,1,2,1,2,0,1,2,0,1,2,0,1,2],[0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[0,1,2,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],[2,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2]]
private theorem vertex_routes (i : Fin 14) : ∀ a : Fin 44,walkAway (presentations i).table a (routes[a.val]!)=0 := by
  fin_cases i <;> exact (by decide +kernel)

theorem literal_vertex_transitive (i : Fin 14) {p z : Point}
    (hp : ∃ x,flat p∈(bodiesAt i x).extremePoints ℝ) (hz : ∃ y,flat z∈(bodiesAt i y).extremePoints ℝ) :
    ∃ g : GroupOfMotions,push g (bodyFamily (bodiesAt i))=bodyFamily (bodiesAt i) ∧ g.val p=z :=
  PathVertices.extreme_transitive (presentations i).packets _ 0 (fun a=>⟨_,vertex_routes i a⟩) hp hz

theorem zero_rows_physical_iff_faces (i : Fin 20) :
    PhysicalTiling (length true) (ZeroReaderRows.flatBodies i) ↔
      (∀ x l,FacetPlane (bodiesAt 0 x) l → ∃ f,even f ∧ ChordFace f (length true) (sectionOn (bodiesAt 0 x) l)) ∧
      (∀ x y,bodiesAt 0 x≠bodiesAt 0 y → IsExtreme ℝ (bodiesAt 0 x) (bodiesAt 0 x∩bodiesAt 0 y)) := by
  rw [ZeroReaderRows.physical_tiling_transfer,physical_tiling_iff]
  exact ⟨fun h=>⟨h.1,h.2.1⟩,fun h=>⟨h.1,h.2,fun _ _=>literal_vertex_transitive 0⟩⟩
end
end SquareHex.MixedMoves.Marked.NativeWalls.E01
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.PathVertices.rank_zero_transitive
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.PathVertices.extreme_transitive
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E01.literal_vertex_transitive
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E01.zero_rows_physical_iff_faces
