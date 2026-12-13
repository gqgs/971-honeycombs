import NativeCanonicalCells
import MixedFullStabilizers

/-! Unregistered native flags are placed material frames. The four physical
corners determine the placement, hence its entire solid. Local finiteness
is derived from incident native bodies, allowing repeated presentations. -/
namespace SquareHex.MixedMoves.Canonical
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites
open KleinFans Template Internal Marked FreeInventory.Variable.Polygon
noncomputable section

abbrev Frame := I4 × GroupOfMotions
def solidAt (b : Bool) (f : Frame) := f.2.val '' pointHull (modelPoints b f.1)
def pointAt (b : Bool) (f : Frame) (r : I4) := f.2.val (sourcePoint b f.1 r)
def tuple (b : Bool) (f : Frame) : PhysicalFlag := (f.1,pointAt b f)

theorem tuple_injective (b : Bool) : Function.Injective (tuple b) := by
  rintro ⟨t,g⟩ ⟨u,h⟩ eq
  have tag : t=u := congrArg Prod.fst eq
  subst u
  have span : Submodule.span ℝ (range (fun i=>unitLift (sourcePoint b t i)))=⊤ := by
    rw [←top_le_iff,←ray_spans b t]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨a,_,id⟩ := source_scale b t i
    exact id ▸ Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  have lin : motionLift (representation.motion g)=motionLift (representation.motion h) := by
    apply LinearMap.ext_on_range span
    intro i
    rw [motion_lift,motion_lift]
    exact congrArg unitLift (congrFun (congrArg Prod.snd eq) i)
  apply congrArg (fun k : GroupOfMotions=>(t,k))
  apply Subtype.ext
  apply Equiv.ext
  intro p
  apply inject_lift
  exact (motion_lift (representation.motion g) p).symm.trans
    ((DFunLike.congr_fun lin (unitLift p)).trans (motion_lift (representation.motion h) p))

variable {I : Type*}
def Frames (b : Bool) (P : I→MeasuredCell) := {f : Frame // solidAt b f∈nativeAtoms P}

def geometricFlagsEquiv (b : Bool) (P : I→MeasuredCell) :
    Frames b P ≃ ↥(geometryFlags b (nativeAtoms P)) := by
  let read (f : Frames b P) : ↥(geometryFlags b (nativeAtoms P)) :=
    ⟨tuple b f.val,f.val.1,representation.motion f.val.2,f.property,rfl⟩
  apply Equiv.ofBijective read
  constructor
  · intro x y h; exact Subtype.ext (tuple_injective b (congrArg Subtype.val h))
  · rintro ⟨_,t,g,body,rfl⟩
    exact ⟨⟨(t,⟨g.toEquiv,g.metric⟩),body⟩,rfl⟩

private theorem site_in_hull (b : Bool) (t j : I4) : site b t j∈pointHull (modelPoints b t) :=
  subset_convexHull ℝ _ (mem_image_of_mem _ (mem_range_self _))

theorem vertex_in_solid (b : Bool) (f : Frame) : pointAt b f 0∈solidAt b f := by
  unfold pointAt
  rw [material_vertex]
  exact ⟨_,site_in_hull b f.1 0,rfl⟩

private theorem sites_in_generators (b : Bool) (t : I4) (g : GroupOfMotions) {T : Set Point}
    (finiteT : T.Finite) (eq : solidAt b (t,g)=pointHull T) (j : I4) : g.val (site b t j)∈T := by
  let m := representation.motion g⁻¹
  have src : pointHull (modelPoints b t)=pointHull (m.toEquiv '' T) := by
    have h := congrArg (fun A : Set Point=>g.val.symm '' A) eq
    change g.val.symm '' (g.val '' _) = m.toEquiv '' pointHull T at h
    rwa [Equiv.symm_image_image,send_hull m finiteT] at h
  have legal : ∀ a i,siteCode a i∈SquareHex.RootCodes.modelVertices (shape a) := by decide
  have extreme := extreme_site (edge_positive b) (shape t) ⟨siteCode t j,legal t j⟩
  change flat (site b t j)∈(convexHull ℝ (flat '' modelPoints b t)).extremePoints ℝ at extreme
  rw [←flat_hull,src,flat_hull] at extreme
  obtain ⟨z,hz,heq⟩ := extremePoints_convexHull_subset extreme
  obtain ⟨w,hw,moved⟩ := hz
  change g.val.symm w=z at moved
  rw [←flat_inj heq,←moved,Equiv.apply_symm_apply]
  exact hw

theorem finite_placements (b : Bool) (A : Set Point) : {f : Frame | solidAt b f=A}.Finite := by
  classical
  rcases ({f : Frame | solidAt b f=A}).eq_empty_or_nonempty with empty|⟨u,hu⟩
  · rw [empty]; exact finite_empty
  have gen := (model_points_finite b u.1).image u.2.val
  let T := u.2.val '' modelPoints b u.1
  have body : A=pointHull T := hu.symm.trans (send_hull (representation.motion u.2) (model_points_finite ..))
  letI : Finite T := gen.to_subtype
  let encode (f : {f : Frame // solidAt b f=A}) : I4 × (I4→T) :=
    (f.val.1,fun j=>⟨_,sites_in_generators b _ _ gen (f.property.trans body) j⟩)
  apply Set.finite_coe_iff.mp (Finite.of_injective encode ?_)
  rintro ⟨⟨t,g⟩,hg⟩ ⟨⟨u,h⟩,hh⟩ eq
  have tag : t=u := congrArg Prod.fst eq
  subst u
  apply Subtype.ext
  apply congrArg (fun k : GroupOfMotions=>(t,k))
  apply Subtype.ext
  apply motion_ext b t (representation.motion g) (representation.motion h)
  intro j
  exact congrArg (fun v : T=>unitLift v.val) (congrFun (congrArg Prod.snd eq) j)

def incidentBodies (B : Set (Set Point)) (p : Point) := {A | A∈B ∧ p∈A}

theorem finite_incident_atoms (P : I→MeasuredCell) (p : Point)
    (fin : (incidentBodies (bodies P) p).Finite) : (incidentBodies (nativeAtoms P) p).Finite := by
  classical
  let D := incidentBodies (bodies P) p
  let owner (A : D) : I := A.property.1.choose
  have id (A : D) : (P (owner A)).body=A.val := A.property.1.choose_spec
  letI : Finite D := fin.to_subtype
  apply (Set.finite_iUnion (fun A : D=>(P (owner A)).finite_pieces)).subset
  rintro X ⟨⟨i,hX⟩,hp⟩
  have hb : p∈(P i).body := (P i).union_pieces ▸ (show p∈⋃₀ (P i).pieces from ⟨X,hX,hp⟩)
  let A : D := ⟨(P i).body,mem_range_self i,hb⟩
  have same : Motion.id.toEquiv '' (P i).body=(P (owner A)).body := by rw [id]; exact image_id _
  have e := (group_motion_iff _ _ _).mp same
  have h : X∈(P (owner A)).pieces := by simpa [Motion.id] using (show Motion.id.toEquiv '' X∈(P (owner A)).pieces from e ▸ mem_image_of_mem (fun Y : Set Point=>Motion.id.toEquiv '' Y) hX)
  exact mem_iUnion.mpr ⟨A,h⟩

def Slice (b : Bool) (P : I→MeasuredCell) (p : Point) := {f : Frames b P // pointAt b f.val 0=p}

theorem finite_slice (b : Bool) (P : I→MeasuredCell) (p : Point)
    (fin : (incidentBodies (bodies P) p).Finite) : Finite (Slice b P p) := by
  let D := incidentBodies (nativeAtoms P) p
  letI : Finite D := (finite_incident_atoms P p fin).to_subtype
  let bank := fun A : D=>{f : Frame | solidAt b f=A.val}
  letI : ∀ A : D,Finite (bank A) := fun A=>(finite_placements b A.val).to_subtype
  let code (f : Slice b P p) : Σ A : D,↥(bank A) :=
    ⟨⟨_,f.val.property,(Eq.mp (congrArg (fun q=>q∈solidAt b f.val.val) f.property) (vertex_in_solid b f.val.val))⟩,f.val.val,rfl⟩
  exact Finite.of_injective code (fun _ _ h=>Subtype.ext (Subtype.ext (congrArg (fun v=>v.2.val) h)))

end
end SquareHex.MixedMoves.Canonical
#print axioms SquareHex.MixedMoves.Canonical.tuple_injective
#print axioms SquareHex.MixedMoves.Canonical.geometricFlagsEquiv
#print axioms SquareHex.MixedMoves.Canonical.finite_placements
#print axioms SquareHex.MixedMoves.Canonical.finite_incident_atoms
#print axioms SquareHex.MixedMoves.Canonical.finite_slice
