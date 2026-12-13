import CanonicalMixedNativeShortMaps
import CanonicalMixedRecoveredBodies

/-! Ambient congruence of measured, unmarked mixed native families versus
the finite rank-and-deletion test on their *constructed* orbit tables.
This uses physical proper ranked intersections, not an archive row,
certificate of residue packets or register equality supplied as input. -/
namespace SquareHex.MixedMoves.Canonical
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites
open KleinFans Template Internal Marked FreeInventory.Variable.Polygon
noncomputable section
variable {I J : Type*} {b : Bool} {P : I→MeasuredCell} {Q : J→MeasuredCell}
variable {h : FaceIncidence b P} {k : FaceIncidence b Q} {g : GroupOfMotions}

theorem has_owner_flag (types : palette b P) (i : I) : ∃ x : Frames b P,Own i x := by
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
  exact ⟨⟨f,bank⟩,mem⟩

theorem Correspondence.carries_region (F : Correspondence h k g) (x : Frames b P) :
    g.val '' (flat ⁻¹' markedRegion h x)=flat ⁻¹' markedRegion k (F.map x) := by
  have walk (a c) : MarkedWalk h a c ↔ MarkedWalk k (F.map a) (F.map c) := by
    apply path_iff
    intro z w
    constructor
    · rintro ⟨r,rfl,ok⟩; exact ⟨r,(F.steps z r).symm,ok.imp id (fun e=>(F.marks z).symm.trans e)⟩
    · rintro ⟨r,e,ok⟩; exact ⟨r,F.map.injective ((F.steps z r).trans e),ok.imp id (fun e=>(F.marks z).trans e)⟩
  have geo (a : Frames b P) (p : Point) : flat (g.val p)∈regionOf b (F.map a).val ↔ flat p∈regionOf b a.val := by
    rw [F.placement]
    change flat (g.val p)∈cut (rebase (g*a.val.2) (Panels.ray b a.val.1)) ↔ _
    have eq : rebase (g*a.val.2) (Panels.ray b a.val.1)=rebase g (rebase a.val.2 (Panels.ray b a.val.1)) :=
      funext (fun j=>compose_ray ..)
    rw [eq]; exact moved_body .. 
  ext p
  obtain ⟨q,rfl⟩ := g.val.surjective p
  rw [g.val.injective.mem_set_image]
  change flat q∈markedRegion h x ↔ flat (g.val q)∈markedRegion k (F.map x)
  constructor
  · intro m
    obtain ⟨a,path,z⟩ := mem_iUnion₂.mp m
    exact mem_iUnion₂.mpr ⟨F.map a,(walk ..).mp path,(geo ..).mpr z⟩
  · intro m
    obtain ⟨a,path,z⟩ := mem_iUnion₂.mp m
    obtain ⟨c,rfl⟩ := F.map.surjective a
    exact mem_iUnion₂.mpr ⟨c,(walk ..).mpr path,(geo ..).mp z⟩

theorem Correspondence.carries_bodies (F : Correspondence h k g) (tp : palette b P) (tq : palette b Q)
    (lp : CompactIncidence b P) (lq : CompactIncidence b Q)
    (sp : InteriorSeparated P) (sq : InteriorSeparated Q) : push g (bodies P)=bodies Q := by
  have moves (i : I) (j : J) (a : Frames b P) (own : Own i a) (target : Own j (F.map a)) :
      g.val '' (P i).body=(Q j).body := by
    have eq := F.carries_region a
    rw [owner_component h lp sp i a own,owner_component k lq sq j (F.map a) target] at eq
    exact eq
  ext A
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    obtain ⟨a,own⟩ := has_owner_flag tp i
    obtain ⟨j,target⟩ := (F.map a).property
    exact ⟨j,(moves i j a own target).symm⟩
  · rintro ⟨j,rfl⟩
    obtain ⟨z,hz⟩ := has_owner_flag tq j
    obtain ⟨a,rfl⟩ := F.map.surjective z
    obtain ⟨i,own⟩ := a.property
    exact ⟨_,mem_range_self i,moves i j a own hz⟩

/-- No tiling-specific table, global chamber labeling, finite pairing
relation, returns, stabilizer, packet or supported-mark premise is supplied. -/
theorem native_short_iff (tp : palette b P) (tq : palette b Q)
    (lp : NativeCompactIncidence P) (lq : NativeCompactIncidence Q)
    (cp : ∀ p : Point,∃ A∈bodies P,p∈A) (cq : ∀ p : Point,∃ A∈bodies Q,p∈A)
    (fp : RankedIntersections b P) (fq : RankedIntersections b Q)
    (sp : InteriorSeparated P) (sq : InteriorSeparated Q)
    (x : Frames b P) (anchor : Frames b Q)
    (xp : PointTransitiveAt b P (pointAt b x.val 0))
    (yq : PointTransitiveAt b Q (pointAt b anchor.val 0)) :
    let h := native_face_incidence tp lp cp fp
    let k := native_face_incidence tq lq cq fq
    (∃ g,push g (bodies P)=bodies Q) ↔ ∃ t : States b Q,∃ ps,
      shortChecks (table h) (table k) (bit h) (bit k) (state x) t ps := by
  let h := native_face_incidence tp lp cp fp
  let k := native_face_incidence tq lq cq fq
  letI := (finite_native_states lp x xp).1
  letI := (finite_native_states lq anchor yq).1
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
#print axioms SquareHex.MixedMoves.Canonical.Correspondence.carries_region
#print axioms SquareHex.MixedMoves.Canonical.Correspondence.carries_bodies
#print axioms SquareHex.MixedMoves.Canonical.native_short_iff
