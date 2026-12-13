import CanonicalMixedNativeOwnerComponents

/-! An unmarked ambient congruence induces a finite synchronous relation
between the recovered full-group quotients. Conversely a successful
relation constructs the ambient congruence and its action on every physical
flag, in both orientations. The recovered records need no catalogue packets. -/
namespace SquareHex.MixedMoves.Canonical
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites
open KleinFans Template Internal Marked FreeInventory.Variable.Polygon
noncomputable section
variable {I J : Type*} {b : Bool} {P : I→MeasuredCell} {Q : J→MeasuredCell}
private def moved (g : GroupOfMotions) (f : Frame) : Frame := (f.1,g*f.2)
private theorem move_solid (g : GroupOfMotions) (f : Frame) :
    solidAt b (moved g f)=g.val '' solidAt b f :=
  (image_image (fun p : Point=>g.val p) (fun p : Point=>f.2.val p) _).symm

structure Correspondence (h : FaceIncidence b P) (k : FaceIncidence b Q) (g : GroupOfMotions) where
  map : Frames b P ≃ Frames b Q
  placement : ∀ x,(map x).val=(x.val.1,g*x.val.2)
  steps : ∀ x r,map (neighbor h x r)=neighbor k (map x) r
  marks : ∀ x,bit h (state x)=bit k (state (map x))

def ofMotion (h : FaceIncidence b P) (k : FaceIncidence b Q) (g : GroupOfMotions)
    (hit : push g (bodies P)=bodies Q) : Correspondence h k g := by
  have atoms : push g (nativeAtoms P)=nativeAtoms Q := atoms_of_native P Q (representation.motion g) hit
  let move (x : Frames b P) : Frames b Q := ⟨moved g x.val,by
    rw [move_solid,←atoms]; exact mem_image_of_mem _ x.property⟩
  have bij : Function.Bijective move := by
    constructor
    · intro x y eq
      exact Subtype.ext (Prod.ext (congrArg (fun f : Frames b Q=>f.val.1) eq)
        (mul_left_cancel (congrArg (fun f : Frames b Q=>f.val.2) eq)))
    · intro y
      let f := moved g⁻¹ y.val
      have inv : push g⁻¹ (nativeAtoms Q)=nativeAtoms P := by rw [←atoms,←push_mul,inv_mul_cancel,push_one]
      have mem : solidAt b f∈nativeAtoms P := by rw [move_solid,←inv]; exact mem_image_of_mem _ y.property
      exact ⟨⟨f,mem⟩,Subtype.ext (Prod.ext rfl (mul_inv_cancel_left ..))⟩
  have steps (x : Frames b P) (r : I4) : move (neighbor h x r)=neighbor k (move x) r := by
    let e := moveCode h x r
    have law := chosen h x r
    have comp : advance b (move x).val e=(move (neighbor h x r)).val :=
      Prod.ext rfl (mul_assoc ..)
    have same := (unique_move k (move x) r).unique (chosen k (move x) r)
      (show Candidate (move x) r e from ⟨law.1,law.2.1,comp.symm ▸ (move (neighbor h x r)).property⟩)
    apply Subtype.ext
    change _=advance b (move x).val (moveCode k (move x) r)
    rw [same,comp]
  refine ⟨Equiv.ofBijective move bij,fun _=>rfl,steps,?_⟩
  intro x
  apply Bool.eq_iff_iff.mpr
  change (bit h (state x)=true ↔ bit k (state (move x))=true)
  rw [bit_iff,bit_iff,←steps]
  change sameOwner P _ _ ↔ sameOwner Q (solidAt b (moved g x.val)) (solidAt b (moved g (neighbor h x 3).val))
  rw [move_solid,move_solid]; exact unmarked_preserves_deletion P Q (representation.motion g) hit _ _

theorem Correspondence.short {h : FaceIncidence b P} {k : FaceIncidence b Q} {g : GroupOfMotions}
    [Finite (States b P)] [Finite (States b Q)] (F : Correspondence h k g) (x : Frames b P) :
    ∃ ps,shortChecks (table h) (table k) (bit h) (bit k) (state x) (state (F.map x)) ps := by
  classical
  let pair := fun a : Frames b P=>(state a,state (F.map a))
  let ps := (range pair).toFinite.toFinset
  have mem (z) : z∈ps ↔ ∃ a,pair a=z := Set.Finite.mem_toFinset _
  refine ⟨ps,(mem _).mpr ⟨x,rfl⟩,?_⟩
  rintro z hz
  obtain ⟨a,rfl⟩ := (mem _).mp hz
  refine ⟨Prod.ext (congrArg Prod.fst (F.placement a)).symm (F.marks a),fun r=>(mem _).mpr ⟨neighbor h a r,?_⟩⟩
  exact Prod.ext rfl (congrArg state (F.steps a r))

def ofShort (h : FaceIncidence b P) (k : FaceIncidence b Q) (x : Frames b P) (y : Frames b Q)
    (px : ∀ a,Gallery h x a) (py : ∀ c,Gallery k y c) {ps}
    (ok : shortChecks (table h) (table k) (bit h) (bit k) (state x) (state y) ps) :
    Correspondence h k (y.val.2*x.val.2⁻¹) := by
  let g := y.val.2*x.val.2⁻¹
  let R (a : Frames b P) (c : Frames b Q) := (state a,state c)∈ps ∧ g*a.val.2=c.val.2
  have start : R x y := ⟨ok.1,inv_mul_cancel_right ..⟩
  have tag {a c} (m : R a c) : a.val.1=c.val.1 := congrArg (fun v : I4×Bool=>v.1) (ok.2 _ m.1).1
  have step {a c} (m : R a c) (r : I4) : R (neighbor h a r) (neighbor k c r) := by
    have n := (ok.2 _ m.1).2 r
    have tags := congrArg Prod.fst (ok.2 _ n).1
    change (neighbor h a r).val.1=(neighbor k c r).val.1 at tags
    have same : moveCode h a r=moveCode k c r := by
      rw [←table_code,←table_code]
      change findCode b a.val.1 r (neighbor h a r).val.1=findCode b c.val.1 r (neighbor k c r).val.1
      rw [tag m,tags]
    refine ⟨n,?_⟩
    change g*(a.val.2*element b _)=c.val.2*element b _
    rw [←mul_assoc,m.2,same]
  have left (a) : ∃ c,R a c := by
    induction px a with
    | refl => exact ⟨y,start⟩
    | tail _ e ih => obtain ⟨r,rfl⟩ := e; obtain ⟨c,mc⟩ := ih; exact ⟨_,step mc r⟩
  have right (c) : ∃ a,R a c := by
    induction py c with
    | refl => exact ⟨x,start⟩
    | tail _ e ih => obtain ⟨r,rfl⟩ := e; obtain ⟨a,ma⟩ := ih; exact ⟨_,step ma r⟩
  have unique {a c d} (hc : R a c) (hd : R a d) : c=d :=
    Subtype.ext (Prod.ext ((tag hc).symm.trans (tag hd)) (hc.2.symm.trans hd.2))
  let f := fun a=>(left a).choose
  have law a : R a (f a) := (left a).choose_spec
  have bij : Function.Bijective f := ⟨fun a c eq=>Subtype.ext
    (Prod.ext ((tag (law a)).trans ((congrArg (fun u : Frames b Q=>u.val.1) eq).trans (tag (law c)).symm))
      (mul_left_cancel ((law a).2.trans ((congrArg (fun u : Frames b Q=>u.val.2) eq).trans (law c).2.symm)))),
    fun d=>by obtain ⟨a,hc⟩ := right d; exact ⟨a,unique (law a) hc⟩⟩
  exact ⟨Equiv.ofBijective f bij,fun a=>Prod.ext (tag (law a)).symm (law a).2.symm,
    fun a r=>unique (law _) (step (law a) r),fun a=>congrArg Prod.snd (ok.2 _ (law a).1).1⟩

end
end SquareHex.MixedMoves.Canonical
#print axioms SquareHex.MixedMoves.Canonical.ofMotion
#print axioms SquareHex.MixedMoves.Canonical.Correspondence.short
#print axioms SquareHex.MixedMoves.Canonical.ofShort
