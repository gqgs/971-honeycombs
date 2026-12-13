import CanonicalMixedUnregisteredGallery

/-! Read the actual unordered family of atoms and the full vertex
stabilizer from the register constructed in root coordinates. -/
namespace SquareHex.MixedMoves.Canonical
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites
open KleinFans Template Internal Marked FreeInventory.Variable.Polygon
noncomputable section
variable {I : Type*} {b : Bool} {P : I→MeasuredCell}

def lifted (h : FaceIncidence b P) (root x : Frames b P) (path : Gallery h root x) :
    (recovered h root).Label := ⟨coordinates root x,(recovered_walk ..).mpr ⟨x,path,rfl⟩⟩

theorem lifted_body (h : FaceIncidence b P) (root x : Frames b P) (path : Gallery h root x) :
    root.val.2.val '' modeledBody (lifted h root x path)=solidAt b x.val := by
  have e := send_hull (representation.motion (root.val.2⁻¹*x.val.2))
    (model_points_finite b x.val.1)
  change (root.val.2⁻¹*x.val.2).val '' pointHull (modelPoints b x.val.1)=modeledBody (lifted h root x path) at e
  rw [←e,image_image]
  change (root.val.2*(root.val.2⁻¹*x.val.2)).val '' _=_
  simp only [mul_inv_cancel_left]; rfl

theorem recovered_atoms (types : palette b P) (loc : NativeCompactIncidence P)
    (cover : ∀ p : Point,∃ A∈bodies P,p∈A) (proper : RankedIntersections b P) (root : Frames b P) :
    let h := native_face_incidence types loc cover proper
    push root.val.2 (modelFamily (table h) (state root) (table_valid h))=nativeAtoms P := by
  let h := native_face_incidence types loc cover proper
  ext A
  constructor
  · rintro ⟨_,⟨y,rfl⟩,rfl⟩
    obtain ⟨x,path,eq⟩ := (recovered_walk h root y.val).mp y.property
    have place : lifted h root x path=y := Subtype.ext eq
    change root.val.2.val '' modeledBody y∈nativeAtoms P
    rw [←place,lifted_body]; exact x.property
  · intro ha
    obtain ⟨z,eq⟩ := types A ha
    let x : Frames b P := ⟨z,eq.symm ▸ ha⟩
    let path := gallery_connected h (flags_locally_finite loc) proper root x
    exact ⟨_,mem_range_self (lifted h root x path),(lifted_body h root x path).trans eq⟩

theorem stabilizer_from_native (types : palette b P) (loc : NativeCompactIncidence P)
    (cover : ∀ p : Point,∃ A∈bodies P,p∈A) (proper : RankedIntersections b P)
    (root : Frames b P) (p : Point) :
    let h := native_face_incidence types loc cover proper
    Nat.card {k : (recovered h root).returns // k.val.val (root.val.2.val.symm p)=root.val.2.val.symm p}
      =Nat.card (bodyStabilizer (bodies P) p) :=
  Nat.card_congr (returnStabilizerEquiv _ root (gallery_connected _ (flags_locally_finite loc) proper root) p)

theorem finite_native_states (loc : NativeCompactIncidence P) (root : Frames b P)
    (trans : PointTransitiveAt b P (pointAt b root.val 0)) :
    let p := pointAt b root.val 0
    Finite (States b P) ∧ Finite (bodyStabilizer (bodies P) p) ∧
      Nat.card (Slice b P p)=Nat.card (States b P)*Nat.card (bodyStabilizer (bodies P) p) := by
  let p := pointAt b root.val 0
  apply physical_weights p _ ⟨root,rfl⟩ trans
  apply (loc {flat p} isCompact_singleton (singleton_subset_iff.mpr (kleinEquiv p).property)).subset
  intro A ha
  exact ⟨ha.1,p,ha.2,mem_singleton _⟩

end
end SquareHex.MixedMoves.Canonical
#print axioms SquareHex.MixedMoves.Canonical.lifted_body
#print axioms SquareHex.MixedMoves.Canonical.recovered_atoms
#print axioms SquareHex.MixedMoves.Canonical.stabilizer_from_native
#print axioms SquareHex.MixedMoves.Canonical.finite_native_states
