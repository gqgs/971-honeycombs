import CanonicalMixedRecoveredRegister

/-! The return group of the recovered quotient is precisely the full
unmarked ambient group, conjugated into root coordinates, when the actual
flags are gallery connected. Reachability itself is proved in both
directions even without that hypothesis. -/
namespace SquareHex.MixedMoves.Canonical
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites
open KleinFans Template Internal Marked FreeInventory.Variable.Polygon
noncomputable section
variable {I : Type*} {b : Bool} {P : I→MeasuredCell}

def Gallery (h : FaceIncidence b P) := Relation.ReflTransGen (fun x y : Frames b P=>∃ r,neighbor h x r=y)
abbrev recovered (h : FaceIncidence b P) (x : Frames b P) := registered b (table h) (state x) (table_valid h)
def coordinates (root x : Frames b P) : States b P × GroupOfMotions :=
  (state x,root.val.2⁻¹*x.val.2)

theorem coordinates_injective (root : Frames b P) : Function.Injective (coordinates root) := by
  intro x y eq
  have st : state x=state y := congrArg Prod.fst eq
  obtain ⟨g,hit,_⟩ := (state_eq x y).mp st
  have tag := congrArg (fun f : Frames b P=>f.val.1) hit
  exact Subtype.ext (Prod.ext tag
    (mul_left_cancel (congrArg Prod.snd eq)))

private theorem next_coords (h : FaceIncidence b P) (root x : Frames b P) (r : I4) :
    (recovered h root).advance (coordinates root x) r=coordinates root (neighbor h x r) := by
  refine Prod.ext ?_ ?_
  · rfl
  change (root.val.2⁻¹*x.val.2)*element b (code b (table h) (state x) r)=root.val.2⁻¹*(x.val.2*_)
  rw [table_code,mul_assoc]

theorem recovered_walk (h : FaceIncidence b P) (root : Frames b P) (z : States b P × GroupOfMotions) :
    (recovered h root).Path (recovered h root).base z ↔
      ∃ x,Gallery h root x ∧ coordinates root x=z := by
  have atRoot : coordinates root root=(recovered h root).base := Prod.ext rfl (inv_mul_cancel _)
  constructor
  · intro path
    induction path with
    | refl => exact ⟨root,.refl,atRoot⟩
    | tail _ e ih =>
      obtain ⟨r,rfl⟩ := e
      obtain ⟨x,walk,rfl⟩ := ih
      exact ⟨neighbor h x r,walk.tail ⟨r,rfl⟩,(next_coords ..).symm⟩
  · rintro ⟨x,path,rfl⟩
    induction path with
    | refl => rw [atRoot]
    | tail _ e ih => obtain ⟨r,rfl⟩ := e; exact ih.tail ⟨r,next_coords ..⟩

def reachedEquiv (h : FaceIncidence b P) (root : Frames b P) :
    {x : Frames b P // Gallery h root x} ≃ (recovered h root).Label := by
  let place (x : {x : Frames b P // Gallery h root x}) : (recovered h root).Label :=
    ⟨coordinates root x.val,(recovered_walk ..).mpr ⟨x.val,x.property,rfl⟩⟩
  apply Equiv.ofBijective place
  constructor
  · intro x y eq; exact Subtype.ext (coordinates_injective root (congrArg Subtype.val eq))
  · intro z
    obtain ⟨x,walk,eq⟩ := (recovered_walk h root z.val).mp z.property
    exact ⟨⟨x,walk⟩,Subtype.ext eq⟩

theorem full_returns (h : FaceIncidence b P) (root : Frames b P)
    (joined : ∀ x,Gallery h root x) (g : GroupOfMotions) :
    g∈(recovered h root).returns ↔ root.val.2*g*root.val.2⁻¹∈full P := by
  constructor
  · intro ret
    obtain ⟨x,_,eq⟩ := (recovered_walk h root (state root,g)).mp ret
    have st : state x=state root := congrArg Prod.fst eq
    obtain ⟨a,hit,_⟩ := (state_eq _ _).mp st.symm
    have placed : a.val*root.val.2=x.val.2 := congrArg (fun f : Frames b P=>f.val.2) hit
    have rel : root.val.2⁻¹*x.val.2=g := congrArg Prod.snd eq
    rw [←rel,←placed]
    simpa only [←mul_assoc,mul_inv_cancel,one_mul, mul_inv_cancel_right] using a.property
  · intro mem
    let a : full P := ⟨root.val.2*g*root.val.2⁻¹,mem⟩
    apply (recovered_walk h root (state root,g)).mpr
    refine ⟨act a root,joined _,Prod.ext (Quotient.sound (s:=orbit b P) ⟨a,rfl⟩).symm ?_⟩
    change root.val.2⁻¹*((root.val.2*g*root.val.2⁻¹)*root.val.2)=g
    simp [mul_assoc]

/-- In physical coordinates the full unmarked stabilizer of any point is
exactly the return stabilizer of the normalized point in the recovered record. -/
def returnStabilizerEquiv (h : FaceIncidence b P) (root : Frames b P)
    (joined : ∀ x,Gallery h root x) (p : Point) :
    {k : (recovered h root).returns // k.val.val (root.val.2.val.symm p)=root.val.2.val.symm p} ≃
      bodyStabilizer (bodies P) p where
  toFun k := ⟨root.val.2*k.val.val*root.val.2⁻¹,(full_returns h root joined _).mp k.val.property,by
    change root.val.2.val (k.val.val.val (root.val.2.val.symm p))=p
    rw [k.property,Equiv.apply_symm_apply]⟩
  invFun k := by
    let g := root.val.2⁻¹*k.val*root.val.2
    have cancel : root.val.2*g*root.val.2⁻¹=k.val := by simp [g,mul_assoc]
    refine ⟨⟨g,(full_returns h root joined _).mpr (cancel.symm ▸ k.property.1)⟩,?_⟩
    change root.val.2.val.symm (k.val.val (root.val.2.val (root.val.2.val.symm p)))=_
    rw [Equiv.apply_symm_apply,k.property.2]
  left_inv k := by apply Subtype.ext; apply Subtype.ext; change _⁻¹*(_*_*_⁻¹)*_= _; simp [mul_assoc]
  right_inv k := by apply Subtype.ext; change _*(_⁻¹*_*_)*_⁻¹=_; simp [mul_assoc]

end
end SquareHex.MixedMoves.Canonical
#print axioms SquareHex.MixedMoves.Canonical.recovered_walk
#print axioms SquareHex.MixedMoves.Canonical.reachedEquiv
#print axioms SquareHex.MixedMoves.Canonical.full_returns
#print axioms SquareHex.MixedMoves.Canonical.returnStabilizerEquiv
