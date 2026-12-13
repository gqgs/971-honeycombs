import MixedCanonicalFlagFaces
import CanonicalMixedNativeShortEquivalence

/-! Move an original vertex of the owner of each flag to a fixed native
vertex. All flag orbits then have representatives in finitely many whole
native cells. This proof applies even if subdivision adds interior vertices. -/
namespace SquareHex.MixedMoves.Canonical
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation
open SquareHex.NativeSites FreeInventory.Variable.Polygon
open KleinFans Template Internal Marked
noncomputable section
variable {I J : Type*} {b : Bool} {P : I→MeasuredCell} {Q : J→MeasuredCell}

def OwnerFlag (b : Bool) (C : MeasuredCell) := {f : Frame // solidAt b f∈C.pieces}

theorem finite_owner_flags (C : MeasuredCell) : Finite (OwnerFlag b C) := by
  letI := C.finite_pieces.to_subtype
  let fiber (A : C.pieces) := {f : Frame // solidAt b f=A.val}
  letI (A : C.pieces) : Finite (fiber A) := (finite_placements b A.val).to_subtype
  let index (x : OwnerFlag b C) : Σ A : C.pieces,fiber A := ⟨⟨_,x.property⟩,x.val,rfl⟩
  exact Finite.of_injective index (fun x y e=>Subtype.ext (congrArg (fun z=>(z.2.val : Frame)) e))

theorem finite_native_flag_states (loc : NativeCompactIncidence P) (trans : NativeVertexTransitive P)
    (root : Frames b P) : Finite (States b P) := by
  classical
  obtain ⟨o,_⟩ := root.property
  let p := (P o).anchor
  let H := incidentBodies (bodies P) p
  have fin : H.Finite := by
    apply (loc {flat p} isCompact_singleton (singleton_subset_iff.mpr (kleinEquiv p).property)).subset
    intro A m; exact ⟨m.1,p,m.2,mem_singleton _⟩
  letI : Finite H := fin.to_subtype
  let owner (A : H) := A.property.1.choose
  have ownerEq (A : H) : (P (owner A)).body=A.val := A.property.1.choose_spec
  let pool := Σ A : H,OwnerFlag b (P (owner A))
  letI (A : H) : Finite (OwnerFlag b (P (owner A))) := finite_owner_flags _
  let read (z : pool) : Frames b P := ⟨z.2.val,owner z.1,z.2.property⟩
  apply Finite.of_surjective (fun z : pool=>state (read z))
  intro s
  obtain ⟨x,rfl⟩ := Quotient.exists_rep s
  obtain ⟨i,own⟩ := x.property
  let a := (P i).anchor
  obtain ⟨g,move⟩ := trans a p ⟨i,(P i).isVertex⟩ ⟨o,(P o).isVertex⟩
  have mem : g.val.val '' (P i).body∈bodies P :=
    g.property ▸ mem_image_of_mem (fun A : Set Point=>g.val.val '' A) (mem_range_self i)
  obtain ⟨j,he⟩ := mem
  have av : a∈(P i).body := (native_vertex_extreme (P i).native (P i).isVertex).1
  change (P j).body=g.val.val '' (P i).body at he
  have pv : p∈(P j).body := by rw [he]; exact ⟨a,av,move⟩
  let A : H := ⟨(P j).body,mem_range_self j,pv⟩
  have same : g.val.val '' (P i).body=(P (owner A)).body := he.symm.trans (ownerEq A).symm
  have transfer := (group_motion_iff _ _ (representation.motion g.val)).mp same
  have m : g.val.val '' solidAt b x.val∈(P (owner A)).pieces :=
    transfer ▸ mem_image_of_mem (fun U : Set Point=>g.val.val '' U) own
  change g.val.val '' (x.val.2.val '' _)∈_ at m
  rw [image_image] at m
  let z : pool := ⟨A,(act g x).val,m⟩
  exact ⟨z,(Quotient.sound (s:=orbit b P) (show ∃ k : full P,act k x=read z from ⟨g,rfl⟩)).symm⟩

/-- Ambient congruence iff the finite rank-and-deletion test succeeds.
The inputs refer to original native cells and their intrinsic mixed palette.
Atomic vertex transitivity and a supplied chamber presentation are unnecessary. -/
theorem native_cells_short_iff (tp : palette b P) (tq : palette b Q)
    (lp : NativeCompactIncidence P) (lq : NativeCompactIncidence Q)
    (cp : ∀ p : Point,∃ A∈bodies P,p∈A) (cq : ∀ p : Point,∃ A∈bodies Q,p∈A)
    (np : NativeFaces P) (nq : NativeFaces Q) (sp : InteriorSeparated P) (sq : InteriorSeparated Q)
    (x : Frames b P) (anchor : Frames b Q) (xp : NativeVertexTransitive P) (yq : NativeVertexTransitive Q) :
    let h := native_face_incidence tp lp cp (physical_ranked_intersections np sp)
    let k := native_face_incidence tq lq cq (physical_ranked_intersections nq sq)
    (∃ g,push g (bodies P)=bodies Q) ↔ ∃ t : States b Q,∃ ps,
      shortChecks (table h) (table k) (bit h) (bit k) (state x) t ps := by
  let fp := physical_ranked_intersections (b:=b) np sp
  let fq := physical_ranked_intersections (b:=b) nq sq
  let h := native_face_incidence tp lp cp fp
  let k := native_face_incidence tq lq cq fq
  letI := finite_native_flag_states lp xp x
  letI := finite_native_flag_states lq yq anchor
  constructor
  · rintro ⟨g,hit⟩
    let F := ofMotion h k g hit
    exact ⟨state (F.map x),F.short x⟩
  · rintro ⟨t,ps,cert⟩
    obtain ⟨y,ey⟩ := Quotient.exists_rep t
    have st : state y=t := ey
    rw [←st] at cert
    let F := ofShort h k x y (gallery_connected h (flags_locally_finite lp) fp x)
      (gallery_connected k (flags_locally_finite lq) fq y) cert
    exact ⟨_,F.carries_bodies tp tq (flags_locally_finite lp) (flags_locally_finite lq) sp sq⟩

end
end SquareHex.MixedMoves.Canonical
#print axioms SquareHex.MixedMoves.Canonical.finite_owner_flags
#print axioms SquareHex.MixedMoves.Canonical.finite_native_flag_states
#print axioms SquareHex.MixedMoves.Canonical.native_cells_short_iff
