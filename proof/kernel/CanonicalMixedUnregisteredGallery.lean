import CanonicalMixedNativeFlagCover

/-! Complete physical facets and compact local finiteness force a gallery
component to fill the Klein ball. A proper face-to-face flag triangulation
therefore has a connected gallery, and its recovered returns exhaust the
full unmarked ambient group. -/
namespace SquareHex.MixedMoves.Canonical
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites
open KleinFans Template Internal Marked FreeInventory.Variable.Polygon SquareHex.Patch
noncomputable section
variable {I : Type*} {b : Bool} {P : I→MeasuredCell}

theorem actual_across (h : FaceIncidence b P) (x : Frames b P) (r : I4) :
    (chamber b x.val).Across (chamber b (neighbor h x r).val) r := by
  have step := adjacent_tetra (state x) x.val.2 r (table_valid h)
  change (chamber b x.val).Across (physicalTetra b (neighbor h x r).val.1 (x.val.2*element b (code b (table h) (state x) r))) r at step
  rw [table_code] at step
  exact step

def componentBody (h : FaceIncidence b P) (x : Frames b P) : Set Triple :=
  {z | ∃ y,Gallery h x y ∧ z∈regionOf b y.val}

/-- A collection closed under crossing the panels through one point
contains a full neighborhood of that point in its physical union. -/
theorem closed_star_neighborhood (h : FaceIncidence b P) (loc : CompactIncidence b P)
    {S : Set (Frames b P)} {p : Triple} (a : Frames b P) (path : a∈S) (inside : p∈regionOf b a.val)
    (steps : ∀ t∈S,p∈regionOf b t.val → ∀ r,p∈regionOf b (neighbor h t r).val → neighbor h t r∈S) :
    p∈interior (⋃ y∈S,regionOf b y.val) := by
  let L := {t : Frames b P // t∈S ∧ p∈regionOf b t.val}
  have hb : p∈ball := by
    obtain ⟨q,_,rfl⟩ := (chamber b a.val).flat_body.ge inside
    exact (kleinEquiv q).property
  have fin := loc {p} isCompact_singleton (singleton_subset_iff.mpr hb)
  letI : Finite L := Set.finite_coe_iff.mpr (fin.subset (fun t ht=>⟨p,ht.2,mem_singleton p⟩))
  let D (t : L) := chamber b t.val.val
  let R := rows D
  have center (t : L) : p∈atom R t := (geometric_atom D t).symm ▸ t.property.2
  let root : L := ⟨a,path,inside⟩
  have near : p∈interior (body R) := by
    apply star_neighborhood R p ⟨root,center root,(geometric_atom D root).symm ▸ (D root).full⟩
      (KleinFans.proper D) (KleinFans.distinct D)
    rintro t _ ⟨r,rfl⟩
    by_cases strict : 0<sideValue R t (facet D t r) p
    · exact Or.inl strict
    right
    have zeroS := le_antisymm (not_lt.mp strict) (center t _ ⟨r,rfl⟩)
    have zero : R.wall (facet D t r) p=0 := by
      cases s : R.side t (facet D t r) <;> simpa [sideValue,SquareHex.Zone.oriented,s] using zeroS
    have across := actual_across h t.val r
    have next := across.panel t.property.2
      ((wall_zero D t r p).mp zero)
    let z : L := ⟨neighbor h t.val r,steps t.val t.property.1 t.property.2 r next,next⟩
    have seam : (D t).Across (D z) r := across
    obtain ⟨eq,opp⟩ := across_rows D t z r seam
    refine ⟨z,⟨r,eq.symm⟩,opp,?_⟩
    intro w hw on
    rw [geometric_atom] at hw ⊢
    exact seam.panel hw ((wall_zero D t r w).mp on)
  apply interior_mono _ near
  rintro q hq
  obtain ⟨t,ht⟩ := mem_iUnion.mp hq
  rw [geometric_atom] at ht
  exact mem_iUnion₂.mpr ⟨t.val,t.property.1,ht⟩

theorem component_open (h : FaceIncidence b P) (loc : CompactIncidence b P) (x : Frames b P) :
    IsOpen (componentBody h x) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨a,path,inside⟩
  have win := closed_star_neighborhood h loc (S:={y | Gallery h x y}) a path inside
    (fun t ht _ r _=>ht.tail ⟨r,rfl⟩)
  exact Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp win) (by
    intro _ m; obtain ⟨y,hy,hm⟩ := mem_iUnion₂.mp m; exact ⟨y,hy,hm⟩)

theorem fills_ball (h : FaceIncidence b P) (loc : CompactIncidence b P) (x : Frames b P) :
    ball⊆componentBody h x := by
  intro z hz
  let o := flat (pointAt b x.val 0)
  have inside : o∈regionOf b x.val := by
    obtain ⟨c,hc,eq⟩ := scaled_corner b x.val 0
    have mem := (chamber b x.val).vertex_mem 0
    rw [eq,normalized_lift _ hc] at mem
    exact mem
  let K := segment ℝ o z
  have compact : IsCompact K := by
    rw [show K=AffineMap.lineMap (k:=ℝ) o z '' Icc 0 1 from segment_eq_image_lineMap ..]
    exact isCompact_Icc.image (AffineMap.lineMap_continuous ..)
  have kb : K⊆ball := ballConvex.segment_subset (kleinEquiv _).property hz
  letI : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp (convex_segment ..).isPreconnected
  let U : Set K := Subtype.val ⁻¹' componentBody h x
  have op : IsOpen U := (component_open h loc x).preimage continuous_subtype_val
  let cells := {y : Frames b P | Gallery h x y ∧ (regionOf b y.val ∩ K).Nonempty}
  have fc : cells.Finite := (loc K compact kb).subset (fun _ m=>m.2)
  have eq : U=Subtype.val ⁻¹' ⋃ y∈cells,regionOf b y.val := by
    ext w
    constructor
    · rintro ⟨y,path,mem⟩
      exact mem_iUnion₂.mpr ⟨y,⟨path,w.val,mem,w.property⟩,mem⟩
    · intro mem
      obtain ⟨y,hy,hw⟩ := mem_iUnion₂.mp mem
      exact ⟨y,hy.1,hw⟩
  have cl : IsClosed U := by
    rw [eq]
    apply IsClosed.preimage continuous_subtype_val
    apply fc.isClosed_biUnion
    intro t _
    change IsClosed (cut (chamber b t.val).ray)
    rw [(chamber b t.val).section_hull]; exact (finite_range _).isCompact_convexHull.isClosed
  have start : U.Nonempty := ⟨⟨o,left_mem_segment ..⟩,x,.refl,inside⟩
  have all := (isClopen_iff.mp ⟨cl,op⟩).resolve_left start.ne_empty
  have last : (⟨z,right_mem_segment ℝ o z⟩ : K)∈U := all.symm ▸ mem_univ _
  exact last

private theorem interior_witness (D : Tetra) : ∃ p∈cut D.ray,∀ j,0<D.form j (sectionMap p) := by
  let v := combine (fun _=>1) D.ray
  have tm : 0<v 3 := by
    simp only [v,combine,one_smul,Pi.add_apply,Fin.sum_univ_four]
    linarith only [D.time 0,D.time 1,D.time 2,D.time 3]
  have pos (j : I4) : 0<D.form j (sectionMap (Tetra.normalize v)) := by
    rw [Tetra.at_normalize tm.ne',map_smul]
    change 0< _*D.form j (combine _ _)
    rw [D.evaluate,one_mul]; exact mul_pos (inv_pos.mpr tm) D.positive
  exact ⟨_,(D.halfspaces _).mpr (fun j=>(pos j).le),pos⟩

theorem gallery_connected (h : FaceIncidence b P) (loc : CompactIncidence b P)
    (proper : RankedIntersections b P) (x y : Frames b P) : Gallery h x y := by
  let D := chamber b y.val
  obtain ⟨p,inside,pos⟩ := interior_witness D
  have inBall : p∈ball := by
    obtain ⟨q,_,rfl⟩ := D.flat_body.ge inside; exact (kleinEquiv q).property
  obtain ⟨z,path,hz⟩ := fills_ball h loc x inBall
  by_contra missing
  have ne : y≠z := fun e=>missing (e.symm ▸ path)
  obtain ⟨k,sub⟩ := proper y z ne
  let L := valueAt D k
  have zero : p∈L ⁻¹' ({0}:Set ℝ) := by
    apply convexHull_min _ ((convex_singleton (0:ℝ)).affine_preimage L) (sub ⟨inside,hz⟩)
    rintro _ ⟨j,diff,_,rfl⟩
    obtain ⟨a,pa,e⟩ := scaled_corner b y.val j
    have on := D.dual k j
    change D.form k ((chamber b y.val).ray j)=_ at on
    rw [if_neg diff.symm,e,map_smul,smul_eq_mul] at on
    change D.form k (sectionMap (flat _))=0
    rw [section_at,map_smul,(mul_eq_zero.mp on).resolve_left pa.ne',smul_zero]
  exact (pos k).ne' zero

theorem native_returns (types : palette b P) (loc : NativeCompactIncidence P)
    (cover : ∀ p : Point,∃ A∈bodies P,p∈A) (proper : RankedIntersections b P)
    (root : Frames b P) (g : GroupOfMotions) :
    let h := native_face_incidence types loc cover proper
    g∈(recovered h root).returns ↔ root.val.2*g*root.val.2⁻¹∈full P :=
  full_returns _ root (gallery_connected _ (flags_locally_finite loc) proper root) g

end
end SquareHex.MixedMoves.Canonical
#print axioms SquareHex.MixedMoves.Canonical.closed_star_neighborhood
#print axioms SquareHex.MixedMoves.Canonical.component_open
#print axioms SquareHex.MixedMoves.Canonical.fills_ball
#print axioms SquareHex.MixedMoves.Canonical.gallery_connected
#print axioms SquareHex.MixedMoves.Canonical.native_returns
