import CanonicalMixedNativeOwnerComponents

/-! Both unordered body equalities of physical registration, in the
original ambient coordinates. Construction of the record, deletion bits,
and both equalities uses no supplied table or owner-to-register map. -/
namespace SquareHex.MixedMoves.Canonical
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites
open KleinFans Template Internal Marked FreeInventory.Variable.Polygon
noncomputable section
variable {I : Type*} {b : Bool} {P : I→MeasuredCell}

def allLabels (h : FaceIncidence b P) (root : Frames b P) (joined : ∀ x,Gallery h root x) :
    Frames b P ≃ (recovered h root).Label :=
  Equiv.ofBijective (fun x=>lifted h root x (joined x)) ⟨
    fun _ _ e=>coordinates_injective root (congrArg Subtype.val e),by
      intro y; obtain ⟨x,_,eq⟩ := (recovered_walk h root y.val).mp y.property
      exact ⟨x,Subtype.ext eq⟩⟩

private theorem coords_step (h : FaceIncidence b P) (root x : Frames b P) (r : I4) :
    (recovered h root).advance (coordinates root x) r=coordinates root (neighbor h x r) := by
  refine Prod.ext rfl ?_
  change (root.val.2⁻¹*x.val.2)*element b (code b (table h) (state x) r)=root.val.2⁻¹*(x.val.2*_)
  rw [table_code,mul_assoc]

private theorem label_val (h : FaceIncidence b P) (root : Frames b P) (joined : ∀ x,Gallery h root x)
    (x : Frames b P) : (allLabels h root joined x).val=coordinates root x := rfl

theorem lift_neighbor (h : FaceIncidence b P) (root : Frames b P) (joined : ∀ x,Gallery h root x)
    (x : Frames b P) (r : I4) :
    (recovered h root).cross (allLabels h root joined x) r=allLabels h root joined (neighbor h x r) := by
  apply Subtype.ext
  change (recovered h root).advance (allLabels h root joined x).val r=(allLabels h root joined (neighbor h x r)).val
  rw [label_val,label_val]
  exact coords_step h root x r

theorem lift_marked_walk (h : FaceIncidence b P) (root : Frames b P) (joined : ∀ x,Gallery h root x)
    (x y : Frames b P) : MarkedWalk h x y ↔ cluster (bit h) (allLabels h root joined x) (allLabels h root joined y) := by
  apply path_iff
  intro a c
  constructor
  · rintro ⟨r,rfl,ok⟩; exact ⟨r,lift_neighbor ..,ok⟩
  · rintro ⟨r,e,ok⟩
    rw [lift_neighbor] at e
    exact ⟨r,(allLabels h root joined).injective e,ok⟩

theorem lift_chamber (h : FaceIncidence b P) (root : Frames b P) (joined : ∀ x,Gallery h root x)
    (x : Frames b P) (p : Point) :
    p∈(recovered h root).placed representation (chambers b (table h)) (allLabels h root joined x) ↔
      flat (root.val.2.val p)∈regionOf b x.val := by
  rw [domain_label]
  let k := root.val.2⁻¹*x.val.2
  let v := Panels.ray b x.val.1
  have e : rebase x.val.2 v=rebase root.val.2 (rebase k v) := by
    have prod : root.val.2*k=x.val.2 := mul_inv_cancel_left ..
    exact prod ▸ funext (fun j=>compose_ray root.val.2 k (v j))
  change flat p∈cut (rebase k v) ↔ flat (root.val.2.val p)∈cut (rebase x.val.2 v)
  rw [e]; exact (moved_body ..).symm

theorem grouped_owner (h : FaceIncidence b P) (loc : CompactIncidence b P) (sep : InteriorSeparated P)
    (root : Frames b P) (joined : ∀ x,Gallery h root x) (i : I) (x : Frames b P) (own : Own i x) :
    root.val.2.val '' groupedBody (bit h) (allLabels h root joined x)=(P i).body := by
  ext p
  obtain ⟨q,rfl⟩ := root.val.2.val.surjective p
  rw [root.val.2.val.injective.mem_set_image]
  change (∃ y,cluster (bit h) (allLabels h root joined x) y ∧ q∈_) ↔
    flat (root.val.2.val q)∈carrier P i
  rw [←owner_component h loc sep i x own]
  constructor
  · rintro ⟨y,walk,inY⟩
    obtain ⟨t,rfl⟩ := (allLabels h root joined).surjective y
    exact mem_iUnion₂.mpr ⟨t,(lift_marked_walk ..).mpr walk,(lift_chamber ..).mp inY⟩
  · intro inside
    obtain ⟨y,path,mem⟩ := mem_iUnion₂.mp inside
    exact ⟨allLabels h root joined y,(lift_marked_walk ..).mp path,(lift_chamber ..).mpr mem⟩

theorem recovered_bodies (types : palette b P) (loc : NativeCompactIncidence P)
    (cover : ∀ p : Point,∃ A∈bodies P,p∈A) (proper : RankedIntersections b P)
    (sep : InteriorSeparated P) (root : Frames b P) :
    let h := native_face_incidence types loc cover proper
    push root.val.2 (groupFamily (table h) (state root) (table_valid h) (bit h))=bodies P := by
  let h := native_face_incidence types loc cover proper
  let joined := gallery_connected h (flags_locally_finite loc) proper root
  have maps := grouped_owner h (flags_locally_finite loc) sep root joined
  ext A
  constructor
  · rintro ⟨_,⟨y,rfl⟩,rfl⟩
    obtain ⟨x,rfl⟩ := (allLabels h root joined).surjective y
    obtain ⟨i,own⟩ := x.property
    exact ⟨i,(maps i x own).symm⟩
  · rintro ⟨i,rfl⟩
    let C := (P i).native
    have oin : C.interiorPoint∈nativeBody C := fun j=>(C.strict j).le
    let p := kleinEquiv.symm ⟨C.interiorPoint,C.inBall oin⟩
    have pi : p∈(P i).body := by
      change flat p∈nativeBody C
      rw [show flat p=C.interiorPoint from congrArg Subtype.val (kleinEquiv.apply_symm_apply _)]; exact oin
    rw [←(P i).union_pieces] at pi
    obtain ⟨A,mem,_⟩ := pi
    have bank : A∈nativeAtoms P := ⟨i,mem⟩
    obtain ⟨f,rfl⟩ := types A bank
    let x : Frames b P := ⟨f,bank⟩
    exact ⟨_,mem_range_self (allLabels h root joined x),maps i x mem⟩

end
end SquareHex.MixedMoves.Canonical
#print axioms SquareHex.MixedMoves.Canonical.allLabels
#print axioms SquareHex.MixedMoves.Canonical.lift_marked_walk
#print axioms SquareHex.MixedMoves.Canonical.lift_chamber
#print axioms SquareHex.MixedMoves.Canonical.grouped_owner
#print axioms SquareHex.MixedMoves.Canonical.recovered_bodies
