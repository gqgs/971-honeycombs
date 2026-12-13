import CanonicalMixedRecoveredRegister

/-! In a locally finite covering by the actual ranked flag simplices,
proper face-to-face intersection gives existence and uniqueness of the
outward material neighbor. There is no incidence, register or vertex-star
hypothesis. The triangulation hypotheses apply to the recovered flags. -/
namespace SquareHex.MixedMoves.Canonical
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites
open KleinFans Template Internal Marked FreeInventory.Variable.Polygon
noncomputable section
variable {I : Type*} {b : Bool} {P : I→MeasuredCell}

def regionOf (b : Bool) (x : Frame) := cut (chamber b x).ray
def valueAt (D : Tetra) (j : I4) : Triple→ᵃ[ℝ]ℝ := (D.form j).toAffineMap.comp sectionMap
private theorem corner_flatten (x : Frame) (j : I4) :
    Tetra.normalize ((chamber b x).ray j)=flat (pointAt b x j) := by
  obtain ⟨k,pos,eq⟩ := scaled_corner b x j
  rw [eq,normalized_lift _ pos]

private theorem at_vertex (D : Tetra) (j k : I4) : valueAt D j (Tetra.normalize (D.ray k))=
    (D.ray k 3)⁻¹*(if j=k then D.scale else 0) := by
  change D.form j (sectionMap _)=_
  rw [Tetra.at_normalize (D.time k).ne',map_smul,D.dual,smul_eq_mul]

/-- A proper common face in a ranked simplicial complex is spanned by
common vertices of equal rank. One rank of the source is omitted. -/
def RankedIntersections (b : Bool) (P : I→MeasuredCell) := ∀ x y : Frames b P,x≠y →
  ∃ k : I4,regionOf b x.val ∩ regionOf b y.val ⊆ convexHull ℝ
    {v | ∃ j,j≠k ∧ pointAt b x.val j=pointAt b y.val j ∧ flat (pointAt b x.val j)=v}

private theorem vanishes {x y : Frames b P} {k i : I4} {u : Triple}
    (h : u∈convexHull ℝ {v | ∃ j,j≠k ∧ pointAt b x.val j=pointAt b y.val j ∧ flat (pointAt b x.val j)=v})
    (off : ∀ j,j≠k → pointAt b x.val j=pointAt b y.val j → j≠i) :
    valueAt (chamber b x.val) i u=0 := by
  let L := valueAt (chamber b x.val) i
  apply (show u∈L ⁻¹' ({0}:Set ℝ) from ?_)
  apply convexHull_min _ ((convex_singleton (0:ℝ)).affine_preimage L) h
  rintro _ ⟨j,ne,eq,rfl⟩
  change valueAt (chamber b x.val) i _=0
  rw [←corner_flatten,at_vertex,if_neg (Ne.symm (off _ ne eq)),mul_zero]

private theorem compact_region (D : Tetra) : IsCompact (cut D.ray) := by
  rw [D.section_hull]; exact (finite_range _).isCompact_convexHull

private theorem in_ball (D : Tetra) : cut D.ray⊆ball := by
  intro u hu; obtain ⟨p,_,rfl⟩ := D.flat_body.ge hu; exact (kleinEquiv p).property

private theorem probe_on (D : Tetra) (r : I4) : valueAt D r (Tetra.normalize (D.panelProbe r))=0 := by
  change D.form r (sectionMap _)=0
  rw [Tetra.at_normalize (D.probe_time r).ne',map_smul]
  change _ • D.form r (combine _ D.ray)=0
  rw [D.evaluate]
  change _ • ((if r=r then (0:ℝ) else 1)*D.scale)=0
  simp

private theorem seam_across {x y : Frame} (h : GeometricSeam b 3 x y) :
    (chamber b x).Across (chamber b y) 3 := by
  obtain ⟨src,rk,_,id⟩ := recognize_face_seam b x y h
  let e := findCode b x.1 3 y.1
  constructor
  · intro j ne
    have raw : (chamber b (advance b x e)).ray j=(chamber b x).ray j := by
      change linearPlacement (x.2*element b e) (Panels.ray b (reads b e).dst j)=linearPlacement x.2 (Panels.ray b x.1 j)
      rw [compose_ray,←src]
      exact congrArg _ (Panels.shared_rays b e j (rk.symm ▸ ne))
    exact (congrArg (fun v : Frame=>(chamber b v).ray j) id).trans raw
  · obtain ⟨c,hc,eq⟩ := scaled_corner b y 3
    rw [eq,map_smul,smul_eq_mul]; exact mul_neg_of_pos_of_neg hc h.2

private theorem negative_open {L : Triple→ᵃ[ℝ]ℝ} {u v : Triple} (zero : L u=0) (neg : L v<0) :
    openSegment ℝ u v⊆{w | L w<0} := by
  intro w hw
  obtain ⟨t,ht,rfl⟩ := openSegment_eq_image_lineMap ℝ u v ▸ hw
  change L (AffineMap.lineMap u v t)<0
  rw [L.apply_lineMap,AffineMap.lineMap_apply_ring,zero,mul_zero,zero_add]
  exact mul_neg_of_pos_of_neg ht.1 neg

/-- Local finiteness is needed only on compact subsets contained in the
open Klein ball. The probe is approached through a compact trial simplex. -/
def CompactIncidence (b : Bool) (P : I→MeasuredCell) := ∀ K : Set Triple,IsCompact K → K⊆ball →
  {x : Frames b P | (regionOf b x.val ∩ K).Nonempty}.Finite

theorem face_exists (loc : CompactIncidence b P) (cover : ∀ z∈ball,∃ x : Frames b P,z∈regionOf b x.val)
    (proper : RankedIntersections b P) (x : Frames b P) : ∃ y : Frames b P,GeometricSeam b 3 x.val y.val := by
  let D := chamber b x.val
  let u := Tetra.normalize (D.panelProbe 3)
  let L := valueAt D 3
  let e := findCode b x.val.1 3 x.val.1
  have typed : ∀ b t,let m:=reads b (findCode b t 3 t); m.src=t ∧ m.rank=3 := by decide
  have ax := model_seam b x.val e (typed b x.val.1).1
  have geo : GeometricSeam b 3 x.val (advance b x.val e) := by
    have rk : (reads b e).rank=3 := (typed b x.val.1).2
    rwa [rk] at ax
  let A := chamber b (advance b x.val e)
  let K := cut A.ray
  have ac := seam_across geo
  have uK : u∈K := D.probe_mem A 3 (fun j ne=>by rw [←ac.share j ne]; exact A.vertex_mem j)
  let v := Tetra.normalize (A.ray 3)
  have vK : v∈K := A.vertex_mem 3
  have vn : L v<0 := by
    change D.form 3 (sectionMap (Tetra.normalize (A.ray 3)))<0
    rw [Tetra.at_normalize (A.time 3).ne',map_smul,smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (A.time _)) ac.other
  let cells := {y : Frames b P | ∃ z∈K,z∈regionOf b y.val ∧ L z<0}
  have finiteCells : cells.Finite := (loc K (compact_region A) (in_ball A)).subset (by
    rintro y ⟨z,hK,hy,_⟩; exact ⟨z,hy,hK⟩)
  have closed := finiteCells.isClosed_biUnion (f:=fun y=>regionOf b y.val) (fun y _=>(compact_region _).isClosed)
  have incl : openSegment ℝ u v ⊆ ⋃ y∈cells,regionOf b y.val := by
    intro z hz
    have zk := A.section_convex.segment_subset uK vK (openSegment_subset_segment ℝ u v hz)
    obtain ⟨y,hy⟩ := cover z (in_ball A zk)
    exact mem_iUnion₂.mpr ⟨y,⟨z,zk,hy,negative_open (probe_on D 3) vn hz⟩,hy⟩
  have hu := closure_minimal incl closed (segment_subset_closure_openSegment (left_mem_segment ℝ u v))
  obtain ⟨y,⟨z,_,zy,neg⟩,uy⟩ := mem_iUnion₂.mp hu
  have ux : u∈regionOf b x.val := D.probe_mem D 3 (fun j _=>D.vertex_mem j)
  have distinct : x≠y := by
    rintro rfl
    exact (not_lt_of_ge ((D.halfspaces _).mp zy 3)) neg
  obtain ⟨k,both⟩ := proper x y distinct
  have hit := both ⟨ux,uy⟩
  have shared (i : I4) (ne : i≠3) : pointAt b y.val i=pointAt b x.val i := by
    by_contra neq
    have zero := vanishes (i:=i) hit (fun j _ eq same=>neq (same ▸ eq.symm))
    exact (D.probe_strict 3 i ne).ne' zero
  refine ⟨y,shared,?_⟩
  by_contra! nn
  have nonneg : cut (chamber b y.val).ray⊆L ⁻¹' Ici 0 := by
    rw [(chamber b y.val).section_hull]
    apply convexHull_min _ ((convex_Ici (0:ℝ)).affine_preimage L)
    rintro _ ⟨i,rfl⟩
    dsimp only
    rw [corner_flatten]
    change 0≤D.form 3 (sectionMap (flat _))
    by_cases hi : i=3
    · rw [hi,section_at,map_smul,smul_eq_mul]
      exact mul_nonneg (radius_pos _).le nn
    · rw [shared i hi,←corner_flatten]
      exact (D.halfspaces _).mp (D.vertex_mem i) 3
  exact (not_lt_of_ge (nonneg zy)) neg

private theorem probe_eq {D A : Tetra} {r : I4} (ac : D.Across A r) :
    A.panelProbe r=D.panelProbe r := by
  change (∑ j,(if j=r then (0:ℝ) else 1) • A.ray j)=∑ j,(if j=r then (0:ℝ) else 1) • D.ray j
  apply Finset.sum_congr rfl
  intro j _
  by_cases eq : j=r
  · simp [eq]
  · rw [ac.share j eq]

private theorem positive_open {L : Triple→ᵃ[ℝ]ℝ} {u v : Triple} (zero : L u=0) (pos : 0<L v) :
    openSegment ℝ u v⊆{w | 0<L w} := by
  intro w hw
  obtain ⟨t,ht,rfl⟩ := openSegment_eq_image_lineMap ℝ u v ▸ hw
  change 0<L (AffineMap.lineMap u v t)
  rw [L.apply_lineMap,AffineMap.lineMap_apply_ring,zero,mul_zero,zero_add]
  exact mul_pos ht.1 pos

theorem face_unique (proper : RankedIntersections b P) {x y z : Frames b P}
    (sy : GeometricSeam b 3 x.val y.val) (sz : GeometricSeam b 3 x.val z.val) : y=z := by
  by_contra ne
  let D := chamber b x.val
  let A := chamber b y.val
  let B := chamber b z.val
  let u := Tetra.normalize (D.panelProbe 3)
  let v := Tetra.normalize (A.ray 3)
  have ay : D.Across A 3 := seam_across sy
  have az : D.Across B 3 := seam_across sz
  have au : Tetra.normalize (A.panelProbe 3)=u := congrArg Tetra.normalize (probe_eq ay)
  have bu : Tetra.normalize (B.panelProbe 3)=u := congrArg Tetra.normalize (probe_eq az)
  have uA : u∈cut A.ray := D.probe_mem A 3 (fun j hj=>by rw [←ay.share j hj]; exact A.vertex_mem j)
  have uB : u∈cut B.ray := D.probe_mem B 3 (fun j hj=>by rw [←az.share j hj]; exact B.vertex_mem j)
  have vA : v∈cut A.ray := A.vertex_mem 3
  have posA : 0<valueAt A 3 v := by
    rw [at_vertex,if_pos rfl]; exact mul_pos (inv_pos.mpr (A.time _)) A.positive
  obtain ⟨c,hc,eq⟩ := az.flip
  have posB : 0<valueAt B 3 v := by
    change 0<B.form 3 (sectionMap (Tetra.normalize (A.ray 3)))
    rw [Tetra.at_normalize (A.time 3).ne',map_smul,smul_eq_mul,eq,LinearMap.smul_apply,smul_eq_mul]
    exact mul_pos (inv_pos.mpr (A.time _)) (mul_pos_of_neg_of_neg hc ay.other)
  let U := ⋂ j : {j : I4 // j≠3},{w | 0<valueAt B j.val w}
  have op : IsOpen U := isOpen_iInter_of_finite fun _=>isOpen_lt continuous_const (valueAt B _).continuous_of_finiteDimensional
  have um : u∈U := mem_iInter.mpr (fun j=>bu ▸ B.probe_strict 3 j.val j.property)
  have close : u∈closure (openSegment ℝ u v) := segment_subset_closure_openSegment (left_mem_segment ..)
  obtain ⟨w,within,between⟩ := mem_closure_iff_nhds.mp close U (op.mem_nhds um)
  have wA := A.section_convex.segment_subset uA vA (openSegment_subset_segment ℝ u v between)
  have wB : w∈cut B.ray := by
    apply (B.halfspaces _).mpr
    intro j
    by_cases equal : j=3
    · subst j; exact ((positive_open (bu ▸ probe_on B 3) posB) between).le
    · exact (show 0<valueAt B j w from mem_iInter.mp within ⟨j,equal⟩).le
  obtain ⟨k,both⟩ := proper y z ne
  have ku := vanishes (i:=k) (both ⟨uA,uB⟩) (fun _ h _=>h)
  have kr : k=3 := by
    by_contra other
    exact (show 0<valueAt A k u from au ▸ A.probe_strict 3 k other).ne' ku
  subst k
  have zero := vanishes (i:=3) (both ⟨wA,wB⟩) (fun _ h _=>h)
  exact ((positive_open (au ▸ probe_on A 3) posA) between).ne' zero

/-- A physical triangulation supplies the only facet hypothesis of
table_valid, bit_iff and recovered_walk. -/
theorem face_incidence_of_cover (loc : CompactIncidence b P)
    (cover : ∀ z∈ball,∃ x : Frames b P,z∈regionOf b x.val)
    (proper : RankedIntersections b P) : FaceIncidence b P := by
  intro x
  obtain ⟨y,hy⟩ := face_exists loc cover proper x
  exact ⟨y,hy,fun _ hz=>face_unique proper hz hy⟩

end
end SquareHex.MixedMoves.Canonical
#print axioms SquareHex.MixedMoves.Canonical.face_exists
#print axioms SquareHex.MixedMoves.Canonical.face_unique
#print axioms SquareHex.MixedMoves.Canonical.face_incidence_of_cover
