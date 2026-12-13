import E01GeometricReaderCensus
namespace SquareHex.MixedMoves.Marked.NativeWalls.AtomicPhysical
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites SquareHex.NativeSites.Physical
open FreeInventory.Variable FreeInventory.Variable.Polygon KleinFans Template Internal Canonical SquareHex.NativeWall SquareHex.NativeBelt MaterialCloud
noncomputable section
variable {S : Type*} [Fintype S] {b : Bool} {T : Table S} {s : S} {ok : Valid b T}

abbrev cells (x : FlagLabel T s ok) := NativeWalls.region (fun _ => false) x

omit [Fintype S] in
theorem cluster_finite (pk : ∀ a r, Nonempty (Packet b T a r)) (x : FlagLabel T s ok) :
    {y | cluster (fun _ => false) x y}.Finite := by
  obtain ⟨Q⟩ := pk x.val.1 3
  apply (finite_range (Q.chart s ok x rfl).label).subset
  intro y path
  apply ((packet_residue Q s ok x rfl y).mp ?_).exists
  change cluster (fun _ => false) x y at path
  induction path with
  | refl => exact .refl
  | tail _ edge ih =>
    obtain ⟨r,eq,on⟩ := edge
    exact ih.tail ⟨r,on.resolve_right Bool.false_ne_true,eq⟩

theorem whole_model (pk : ∀ a r,Nonempty (Packet b T a r)) (x : FlagLabel T s ok) :
    cells x = flat '' modeledBody x := congrArg _ (unmarked_model pk (fun _=>rfl) x)

theorem zero_supports (pk : ∀ a r,Nonempty (Packet b T a r)) :
    supportedCuts (s:=s) (ok:=ok) (fun _=>false) := by
  intro x _ p hp
  exact supports_model x ((unmarked_model pk (fun _=>rfl) x) ▸ hp)

theorem regular (pk : ∀ a r,Nonempty (Packet b T a r)) (x : FlagLabel T s ok) {l : R4}
    (fac : FacetPlane (cells x) l) :
    ∃ f, even f ∧ ChordFace f (length b) (sectionOn (cells x) l) := by
  obtain ⟨y,path,_,plane⟩ := all_facet_planes pk (fun _=>rfl) (zero_supports pk) x (cluster_finite pk x) fac
  have h : cells x∩{z | affineRow l z=0}=(flat '' modeledBody y)∩heldPlane y := by
    rw [show cells x=cells y from same_region pk (fun _=>rfl) path, whole_model pk,
      show {z | affineRow l z=0}=heldPlane y from Set.ext plane]
  refine ⟨Prototypes.kind (T.tag y.val.1),?_,?_⟩
  · unfold Prototypes.kind;split <;> simp [even]
  · have sections := congrArg (fun U : Set Triple => flat ⁻¹' U) h
    change sectionOn (cells x) l = _ at sections
    rw [sections]
    exact Prototypes.polygon y

/-- Valid material rank residues and a finite away-from-zero routing suffice
for the full manuscript tiling predicate at either mixed metric. -/
theorem physical_tiling (pk : ∀ a r,Nonempty (Packet b T a r)) (a : S)
    (routes : ∀ k, ∃ w, PathVertices.walkAway T k w=a) :
    PhysicalTiling (length b) (cells (s:=s) (ok:=ok)) := by
  have sy : erasedSymmetric (V:=T) (fun _=>false) := fun _=>rfl
  have walls := zero_supports (s:=s) (ok:=ok) pk
  refine ⟨?_,physical_cover pk _,physical_local_finiteness pk sy,?_,physical_interiors pk sy,?_⟩
  · intro x
    have fin := cluster_finite pk x
    obtain ⟨F,hF,eq⟩ := finite_hull pk sy walls x fin
    change convexHull ℝ F = cells x at eq
    exact ⟨finite_halfspaces pk sy walls x fin,eq ▸ hF.isCompact_convexHull,region_in_ball _ _,region_full _ _,fun _=>regular pk x⟩
  · intro x y _
    exact intersections_extreme pk sy walls (fun z _=>(whole_model pk z ▸ Subset.rfl)) x y
  · exact fun _ _ => PathVertices.extreme_transitive pk _ a routes

theorem native_family (pk : ∀ a r,Nonempty (Packet b T a r)) :
    bodyFamily (cells (s:=s) (ok:=ok))=modelFamily T s ok := by
  unfold bodyFamily modelFamily
  apply congrArg range
  funext x
  rw [whole_model pk,flat_inj.preimage_image]
end
end SquareHex.MixedMoves.Marked.NativeWalls.AtomicPhysical
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.AtomicPhysical.cluster_finite
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.AtomicPhysical.physical_tiling
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.AtomicPhysical.native_family
