import MixedCanonicalSurvival
import RankedFaceChains
import MixedTemplateSeparation

/-! Exposed carriers of each measured flag rank. The construction identifies
their actual finite vertex sets and positive projective centers. -/
namespace SquareHex.MixedMoves.Canonical.Carriers
open Set Census Census.Geometry Census.Projective Census.Geometry.Orientation
open SquareHex.NativeSites SquareHex.RootCodes FreeInventory.Variable.Polygon
open Material KleinFans Template Internal
noncomputable section

abbrev Idx (t r : I4) := ↥(codes t r)
def vertex (b : Bool) (x : Frame) (r : I4) (v : Idx x.1 r) : Point :=
  x.2.val (prototypePoint (shape x.1) (length b) ⟨v.val,((material_support x.1).2.2.2 r).1 v.property⟩)
def vertices (b : Bool) (x : Frame) (r : I4) : Finset Point := by
  classical exact Finset.univ.image (vertex b x r)
def face (b : Bool) (x : Frame) (r : I4) : Set Triple :=
  convexHull ℝ (flat '' (vertices b x r : Set Point))

theorem members (b : Bool) (x : Frame) (r : I4) :
    (vertices b x r : Set Point)=range (vertex b x r) := by classical simp [vertices]

private theorem decoded (b : Bool) (t : I4) (v : ModelIndex (shape t)) :
    unitLift (prototypePoint (shape t) (length b) v)=combine (fun i=>(baryCoeffs t v.val i:ℝ)) (frame b t) := by
  have test : ∀ u,∀ p∈modelVertices (shape u),∀ j,
      ∑ i,baryCoeffs u p i*homogeneous (siteCode u i) j=homogeneous p j := by decide
  have points (i) : frame b t i=materialLift (shape t) (length b) (siteCode t i) := (Material.lifted _ _ ⟨_,_⟩).symm
  rw [←Material.lifted,show frame b t=(fun i=>materialLift (shape t) (length b) (siteCode t i)) from funext points]
  symm; unfold materialLift combine
  simp only [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
  rw [←Finset.sum_smul]; congr 1; exact_mod_cast test t v.val v.property j

theorem site_lift_coordinates (b : Bool) (t : I4) (v : ModelIndex (shape t)) :
    unitLift (prototypePoint (shape t) (length b) v)=combine (fun i=>(baryCoeffs t v.val i:ℝ)) (frame b t) :=
  decoded b t v

private def co (r i : I4) : ℤ := if r < i then 1 else 0
private def hgt (t r : I4) (v : Vector3) : ℤ := ∑ i,co r i*baryCoeffs t v i
private theorem signs : ∀ t r,∀ v∈modelVertices (shape t),0≤hgt t r v ∧ (hgt t r v=0 ↔ v∈codes t r) := by decide
private theorem nested_codes : ∀ t i j : I4,i≤j → codes t i⊆codes t j := by decide

private def row (b : Bool) (x : Frame) (r : I4) : Triple→ᵃ[ℝ]ℝ :=
  ((linearRow b x.1 (fun i=>(co r i,0))).comp (motionLift (representation.motion x.2⁻¹))).toAffineMap.comp sectionMap

private theorem height (b : Bool) (x : Frame) (r : I4) (v : ModelIndex (shape x.1)) :
    let p := x.2.val (prototypePoint (shape x.1) (length b) v)
    row b x r (flat p)=radius p*(hgt x.1 r v.val:ℝ) := by
  intro p
  change linearRow b x.1 (fun i=>(co r i,0)) (motionLift (representation.motion x.2⁻¹) (sectionMap (flat p)))=_
  rw [section_at,map_smul,map_smul,smul_eq_mul,motion_lift]
  change radius p*linearRow b x.1 (fun i=>(co r i,0)) (unitLift (x.2.val.symm (x.2.val _)))=_
  rw [Equiv.symm_apply_apply,decoded,row_apply]
  simp [zval,hgt]

theorem vertices_mono (b : Bool) (x : Frame) {i j : I4} (le : i≤j) :
    (vertices b x i : Set Point)⊆vertices b x j := by
  rw [members,members]; rintro _ ⟨v,rfl⟩
  exact ⟨⟨v.val,nested_codes x.1 i j le v.property⟩,rfl⟩

theorem outer (b : Bool) (x : Frame) : face b x 3=flat '' solidAt b x := by
  have h := send_hull (representation.motion x.2) (model_points_finite b x.1)
  change x.2.val '' pointHull (modelPoints b x.1)=_ at h
  unfold solidAt; rw [h,flat_hull]
  unfold face; congr 2
  rw [members]; ext p; constructor
  · rintro ⟨v,rfl⟩; exact ⟨_,⟨_,rfl⟩,rfl⟩
  · rintro ⟨_,⟨v,rfl⟩,rfl⟩
    exact ⟨⟨v.val,by exact v.property⟩,rfl⟩

/-- The hull of the vertices of any rank is an exposed face of its
entire physical solid, including after an arbitrary ambient rebasing. -/
theorem exposed (b : Bool) (x : Frame) (r : I4) :
    face b x r=flat '' solidAt b x ∩ {p | row b x r p=0} := by
  let W := flat '' (vertices b x 3 : Set Point)
  have pos : ∀ z∈W,0≤row b x r z := by
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨v,rfl⟩ := members b x 3 ▸ hp
    exact (height b x r _).symm ▸ mul_nonneg (radius_pos _).le
      (Int.cast_nonneg.mpr (signs x.1 r v.val (((material_support x.1).2.2.2 3).1 v.property)).1)
  have eq : W∩{p | row b x r p=0}=flat '' (vertices b x r : Set Point) := by
    ext z; constructor
    · rintro ⟨⟨p,hp,rfl⟩,hz⟩
      obtain ⟨v,rfl⟩ := members b x 3 ▸ hp
      have hv := ((material_support x.1).2.2.2 3).1 v.property
      let u : ModelIndex (shape x.1) := ⟨v.val,hv⟩
      have e : radius (vertex b x 3 v)*(hgt x.1 r v.val:ℝ)=0 := (height b x r u).symm.trans hz
      have z : hgt x.1 r v.val=0 := Int.cast_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (radius_pos _).ne')
      exact ⟨_,(members b x r).symm ▸ ⟨⟨v.val,(signs x.1 r _ hv).2.mp z⟩,rfl⟩,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      refine ⟨⟨p,vertices_mono b x (Fin.le_last _) hp,rfl⟩,?_⟩
      obtain ⟨v,rfl⟩ := members b x r ▸ hp
      let u : ModelIndex (shape x.1) := ⟨v.val,((material_support x.1).2.2.2 r).1 v.property⟩
      have z := (signs x.1 r _ u.property).2.mpr v.property
      change row b x r (flat (x.2.val (prototypePoint _ _ u)))=0
      rw [height,z,Int.cast_zero,mul_zero]
  rw [←outer]; change _=convexHull ℝ W ∩ _
  rw [SquareHex.Patch.zero_face W (row b x r) pos,eq]; rfl

theorem facet (b : Bool) (x : Frame) (r : I4) :
    IsExtreme ℝ (flat '' solidAt b x) (face b x r) := by
  have le : ∀ p∈flat '' solidAt b x,0≤row b x r p := by
    rw [←outer]; apply convexHull_min _ ((convex_Ici (0:ℝ)).affine_preimage _)
    rintro _ ⟨p,hp,rfl⟩; obtain ⟨v,rfl⟩ := members b x 3 ▸ hp
    have hv := ((material_support x.1).2.2.2 3).1 v.property
    change 0≤row b x r (flat (vertex b x 3 v))
    exact (height b x r ⟨v.val,hv⟩).symm ▸ mul_nonneg (radius_pos _).le (Int.cast_nonneg.mpr (signs x.1 r _ hv).1)
  rw [exposed]; refine ⟨inter_subset_left,?_⟩
  intro u hu v hv z hz seg
  obtain ⟨t,ht,e⟩ := openSegment_eq_image_lineMap ℝ u v ▸ seg
  have z0 := hz.2; change row b x r z=0 at z0
  rw [←e,(row b x r).apply_lineMap,AffineMap.lineMap_apply_ring] at z0
  refine ⟨hu,le_antisymm ?_ (le u hu)⟩; by_contra! h
  linarith only [z0,mul_pos (sub_pos.mpr ht.2) h,mul_nonneg ht.1.le (le v hv)]

end
end SquareHex.MixedMoves.Canonical.Carriers
#print axioms SquareHex.MixedMoves.Canonical.Carriers.exposed
#print axioms SquareHex.MixedMoves.Canonical.Carriers.facet
