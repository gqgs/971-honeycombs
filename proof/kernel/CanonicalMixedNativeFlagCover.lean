import CanonicalMixedUnregisteredFacetCover
import CanonicalMixedRecoveredHolonomy
import MixedBatch40M1S08
import MixedBatch73M0S01

/-! Transfer compact local finiteness and coverage from unmarked measured
native cells to their physical flags. One certified arrangement per metric
supplies the intrinsic subdivision of a *single* prototype. No registration
of the tiling under consideration is used. -/
namespace SquareHex.MixedMoves.Canonical
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites
open KleinFans Template Internal Marked FreeInventory.Variable.Polygon
noncomputable section
variable {I : Type*} {b : Bool} {P : I→MeasuredCell}

private theorem calibrated (b : Bool) (t : I4) : ∃ n,∃ V : Table (Fin n),∃ s,∃ _ : Valid b V,
    (∀ a r,Nonempty (Packet b V a r)) ∧ V.tag s=t := by
  cases b with
  | false =>
    let V := MixedBatch40M1S08Cols.rows 0
    have cov : Function.Surjective V.tag := by unfold Function.Surjective; decide
    obtain ⟨s,tag⟩ := cov t
    exact ⟨_,V,s,(MixedBatch40M1S08Cols.firstRanks _).1,MixedBatch40M1S08.packets _,tag⟩
  | true =>
    let V := MixedBatch73M0S01Cols.rows 0
    have cov : Function.Surjective V.tag := by unfold Function.Surjective; decide
    obtain ⟨s,tag⟩ := cov t
    exact ⟨_,V,s,(MixedBatch73M0S01Cols.firstRanks _).1,MixedBatch73M0S01.packets _,tag⟩

private def place {S : Type*} {V : Table S} {s : S} {ok : Valid b V}
    (g : GroupOfMotions) (y : FlagLabel V s ok) : Frame := (V.tag y.val.1,g*y.val.2)

private theorem solid_place {S : Type*} {V : Table S} {s : S} {ok : Valid b V}
    (g : GroupOfMotions) (y : FlagLabel V s ok) : solidAt b (place g y)=g.val '' modeledBody y := by
  have e := send_hull (representation.motion y.val.2) (model_points_finite b (V.tag y.val.1))
  change y.val.2.val '' _=modeledBody y at e
  rw [←e,image_image]; rfl

private theorem chamber_place {S : Type*} {V : Table S} {s : S} {ok : Valid b V}
    (g : GroupOfMotions) (y : FlagLabel V s ok) (p : Point) :
    flat (g.val p)∈regionOf b (place g y) ↔ p∈(registered b V s ok).placed representation (chambers b V) y := by
  rw [domain_label]
  change flat (g.val p)∈cut (rebase (g*y.val.2) (Panels.ray b (V.tag y.val.1))) ↔ flat p∈cut (rebase y.val.2 _)
  have e : rebase (g*y.val.2) (Panels.ray b (V.tag y.val.1))=rebase g (rebase y.val.2 (Panels.ray b (V.tag y.val.1))) :=
    funext (fun j=>compose_ray g y.val.2 _)
  rw [e]; exact moved_body g _ p

/-- Every placed prototype is exactly the union of the actual closed flag
tetrahedra of that body. Tags need not be chosen uniquely in advance. -/
theorem prototype_union (x : Frame) (p : Point) :
    p∈solidAt b x ↔ ∃ z : Frame,solidAt b z=solidAt b x ∧ flat p∈regionOf b z := by
  have inside (z : Frame) (p : Point) (hp : flat p∈regionOf b z) : p∈solidAt b z := by
    obtain ⟨_,V,s,ok,_,tag⟩ := calibrated b z.1
    let a := (registered b V s ok).rootLabel
    have fr : place z.2 a=z := Prod.ext tag (mul_one _)
    have mem := (chamber_place z.2 a (z.2.val.symm p)).mp (by rw [fr,Equiv.apply_symm_apply]; exact hp)
    rw [←fr,solid_place]
    exact ⟨_,chamber_in_model a mem,z.2.val.apply_symm_apply p⟩
  constructor
  · intro hp
    obtain ⟨_,V,s,ok,pack,tag⟩ := calibrated b x.1
    let a := (registered b V s ok).rootLabel
    have fr : place x.2 a=x := Prod.ext tag (mul_one _)
    rw [←fr,solid_place,←physical_atom pack] at hp
    obtain ⟨q,⟨z,walk,mem⟩,rfl⟩ := hp
    exact ⟨place x.2 z,(solid_place x.2 z).trans (by rw [same_model walk,←solid_place,fr]),
      (chamber_place x.2 z q).mpr mem⟩
  · rintro ⟨z,eq,hz⟩; exact eq ▸ inside z p hz

def palette (b : Bool) (P : I→MeasuredCell) := ∀ A∈nativeAtoms P,∃ f : Frame,solidAt b f=A

def NativeCompactIncidence (P : I→MeasuredCell) := ∀ K : Set Triple,IsCompact K → K⊆ball →
  {A : Set Point | A∈bodies P ∧ ∃ p∈A,flat p∈K}.Finite

theorem flags_cover (types : palette b P) (cover : ∀ p : Point,∃ A∈bodies P,p∈A)
    (z : Triple) (hz : z∈ball) : ∃ f : Frames b P,z∈regionOf b f.val := by
  let p := kleinEquiv.symm ⟨z,hz⟩
  have flat_p : flat p=z := congrArg Subtype.val (kleinEquiv.apply_symm_apply _)
  obtain ⟨_,⟨i,rfl⟩,mem⟩ := cover p
  change p∈(P i).body at mem
  rw [←(P i).union_pieces] at mem
  obtain ⟨A,hA,pA⟩ := mem
  have bank : A∈nativeAtoms P := ⟨i,hA⟩
  obtain ⟨x,rfl⟩ := types A bank
  obtain ⟨y,eq,inside⟩ := (prototype_union x p).mp pA
  exact ⟨⟨y,eq.symm ▸ bank⟩,flat_p ▸ inside⟩

theorem flags_locally_finite (loc : NativeCompactIncidence P) : CompactIncidence b P := by
  classical
  intro K compact inBall
  let B := {A : Set Point | A∈bodies P ∧ ∃ p∈A,flat p∈K}
  letI : Finite B := (loc K compact inBall).to_subtype
  let owner (A : B) := A.property.1.choose
  have ownerEq (A : B) : (P (owner A)).body=A.val := A.property.1.choose_spec
  let pieces (A : B) := (P (owner A)).pieces
  letI (A : B) : Finite (pieces A) := (P (owner A)).finite_pieces.to_subtype
  let candidates (A : B) (U : pieces A) := {f : Frame | solidAt b f=U.val}
  letI (A : B) (U : pieces A) : Finite (candidates A U) := (finite_placements b U.val).to_subtype
  let pool := Σ A : B,Σ U : pieces A,↥(candidates A U)
  let read := fun v : pool=>v.2.2.val
  apply Set.finite_coe_iff.mp
  let F := {f : Frames b P // (regionOf b f.val ∩ K).Nonempty}
  have inPool (f : F) : ∃ a : pool,read a=f.val.val := by
    obtain ⟨z,hz,k⟩ := f.property
    let p := kleinEquiv.symm ⟨z,inBall k⟩
    have fp : flat p=z := congrArg Subtype.val (kleinEquiv.apply_symm_apply _)
    have atom : p∈solidAt b f.val.val := (prototype_union ..).mpr ⟨_,rfl,fp.symm ▸ hz⟩
    obtain ⟨i,mem⟩ := f.val.property
    have pb : p∈(P i).body := (P i).union_pieces ▸ (show p∈⋃₀ (P i).pieces from ⟨_,mem,atom⟩)
    let A : B := ⟨(P i).body,mem_range_self i,p,pb,fp.symm ▸ k⟩
    have same : Motion.id.toEquiv '' (P i).body=(P (owner A)).body := by rw [ownerEq]; exact image_id _
    have setEq := (group_motion_iff _ _ _).mp same
    have samePieces : (P i).pieces=(P (owner A)).pieces := by simpa [Motion.id] using setEq
    let U : pieces A := ⟨solidAt b f.val.val,by change solidAt b f.val.val∈(P (owner A)).pieces; rwa [←samePieces]⟩
    exact ⟨⟨A,U,f.val.val,rfl⟩,rfl⟩
  exact Finite.of_injective (fun f=>(inPool f).choose) (fun a c e=>
    Subtype.ext (Subtype.ext ((inPool a).choose_spec.symm.trans ((congrArg read e).trans (inPool c).choose_spec))))

theorem native_face_incidence (types : palette b P) (loc : NativeCompactIncidence P)
    (cover : ∀ p : Point,∃ A∈bodies P,p∈A) (proper : RankedIntersections b P) :
    FaceIncidence b P := face_incidence_of_cover (flags_locally_finite loc) (flags_cover types cover) proper

end
end SquareHex.MixedMoves.Canonical
#print axioms SquareHex.MixedMoves.Canonical.prototype_union
#print axioms SquareHex.MixedMoves.Canonical.flags_cover
#print axioms SquareHex.MixedMoves.Canonical.flags_locally_finite
#print axioms SquareHex.MixedMoves.Canonical.native_face_incidence
