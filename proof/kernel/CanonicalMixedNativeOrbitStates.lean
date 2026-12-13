import CanonicalMixedUnregisteredFlags

/-! The quotient of physical flags by the full unmarked ambient group.
Every state has exactly one vertex stabilizer's worth of representatives at
a transitive vertex. Neither the subgroup nor the quotient is supplied. -/
namespace SquareHex.MixedMoves.Canonical
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites
open KleinFans Template Internal Marked FreeInventory.Variable.Polygon
noncomputable section

variable {I : Type*}
def push (g : GroupOfMotions) (B : Set (Set Point)) := (fun A : Set Point=>g.val '' A) '' B

theorem push_mul (g h : GroupOfMotions) (B : Set (Set Point)) : push (g*h) B=push g (push h B) := by
  unfold push
  rw [image_image]
  congr 1
  funext A
  exact (image_image (fun p : Point=>g.val p) (fun p : Point=>h.val p) A).symm

theorem push_one (B : Set (Set Point)) : push 1 B=B := by
  change (fun A : Set Point=>id '' A) '' B=B
  simp

def full (P : I→MeasuredCell) : Subgroup GroupOfMotions where
  carrier := {g | push g (bodies P)=bodies P}
  one_mem' := push_one _
  mul_mem' := by intro g h hg hh; change push (g*h) _=_; rw [push_mul,hh,hg]
  inv_mem' := by
    intro g hg
    change push g (bodies P)=bodies P at hg
    calc
      push g⁻¹ (bodies P) = push g⁻¹ (push g (bodies P)) := congrArg (push g⁻¹) hg.symm
      _ = bodies P := by rw [←push_mul,inv_mul_cancel,push_one]

variable {b : Bool} {P : I→MeasuredCell}
def act (g : full P) (x : Frames b P) : Frames b P := by
  refine ⟨(x.val.1,g.val*x.val.2),?_⟩
  have eq := atoms_of_native P P (representation.motion g.val) g.property
  have m := mem_image_of_mem (fun A : Set Point=>g.val.val '' A) x.property
  change (fun A : Set Point=>g.val.val '' A) '' nativeAtoms P=nativeAtoms P at eq
  rw [eq] at m
  change g.val.val '' (x.val.2.val '' _)∈nativeAtoms P at m
  rw [image_image] at m
  exact m

theorem act_one (x : Frames b P) : act 1 x=x := by
  apply Subtype.ext
  exact Prod.ext rfl (one_mul _)

theorem act_mul (g h : full P) (x : Frames b P) : act (g*h) x=act g (act h x) := by
  apply Subtype.ext
  exact Prod.ext rfl (mul_assoc ..)

theorem act_free {g h : full P} (x : Frames b P) (eq : act g x=act h x) : g=h := by
  apply Subtype.ext
  exact mul_right_cancel (congrArg (fun f : Frames b P=>f.val.2) eq)

def orbit (b : Bool) (P : I→MeasuredCell) : Setoid (Frames b P) where
  r x y := ∃ g : full P,act g x=y
  iseqv := ⟨fun x=>⟨1,act_one x⟩,
    fun {x _} ⟨g,e⟩=>⟨g⁻¹,by rw [←e,←act_mul,inv_mul_cancel,act_one]⟩,
    fun ⟨g,e⟩ ⟨h,k⟩=>⟨h*g,by rw [act_mul,e,k]⟩⟩

abbrev States (b : Bool) (P : I→MeasuredCell) := Quotient (orbit b P)
def state (x : Frames b P) : States b P := Quotient.mk _ x

theorem state_eq (x y : Frames b P) : state x=state y ↔ ∃! g : full P,act g x=y := by
  constructor
  · intro h
    obtain ⟨g,hit⟩ := Quotient.exact h
    exact ⟨g,hit,fun _ h=>act_free x (h.trans hit.symm)⟩
  · rintro ⟨g,h,_⟩; exact Quotient.sound ⟨g,h⟩

def PointTransitiveAt (b : Bool) (P : I→MeasuredCell) (p : Point) :=
  ∀ x : Frames b P,∃ g : full P,g.val.val (pointAt b x.val 0)=p

theorem meets_slice (p : Point) (trans : PointTransitiveAt b P p) :
    Function.Surjective (fun f : Slice b P p=>state f.val) := by
  intro q
  induction q using Quotient.inductionOn with
  | _ x =>
    obtain ⟨g,hit⟩ := trans x
    exact ⟨⟨act g x,hit⟩,(Quotient.sound (s:=orbit b P) ⟨g,rfl⟩).symm⟩

/-- An unmarked motion fixing the point is determined freely by the image
of one incident flag. All representatives of the same global orbit occur. -/
def localCopies (p : Point) (x : Slice b P p) :
    bodyStabilizer (bodies P) p ≃ {f : Slice b P p // state f.val=state x.val} := by
  let map (g : bodyStabilizer (bodies P) p) : {f : Slice b P p // state f.val=state x.val} := by
    let h : full P := ⟨g.val,g.property.1⟩
    have atPoint : pointAt b (act h x.val).val 0=p :=
      (congrArg g.val.val x.property).trans g.property.2
    exact ⟨⟨act h x.val,atPoint⟩,(Quotient.sound (s:=orbit b P) ⟨h,rfl⟩).symm⟩
  apply Equiv.ofBijective map
  constructor
  · intro g h eq
    have same := act_free x.val (congrArg (fun f : {f : Slice b P p // state f.val=state x.val}=>f.val.val) eq)
    exact Subtype.ext (congrArg (fun k : full P=>k.val) same)
  · intro f
    obtain ⟨h,hit,_⟩ := (state_eq _ _).mp f.property.symm
    have actual := congrArg (fun z : Frames b P=>pointAt b z.val 0) hit
    change h.val.val (pointAt b x.val.val 0)=pointAt b f.val.val.val 0 at actual
    have fixed := (congrArg h.val.val x.property).symm.trans (actual.trans f.val.property)
    exact ⟨⟨h.val,h.property,fixed⟩,Subtype.ext (Subtype.ext hit)⟩

def sliceEquiv (p : Point) (trans : PointTransitiveAt b P p) :
    Slice b P p ≃ States b P × bodyStabilizer (bodies P) p := by
  let rep := fun q : States b P=>(meets_slice p trans q).choose
  have hit (q : States b P) : state (rep q).val=q := (meets_slice p trans q).choose_spec
  let fiber := fun q : States b P=>{f : Slice b P p // state f.val=q}
  let identify (q : States b P) : fiber q ≃ bodyStabilizer (bodies P) p := by
    exact (Equiv.subtypeEquivRight (fun f=>by rw [hit q])).trans (localCopies p (rep q)).symm
  exact (Equiv.sigmaFiberEquiv (fun f : Slice b P p=>state f.val)).symm.trans
    ((Equiv.sigmaCongrRight identify).trans (Equiv.sigmaEquivProd ..))

theorem physical_weights (p : Point) (fin : (incidentBodies (bodies P) p).Finite)
    (base : Slice b P p) (trans : PointTransitiveAt b P p) :
    Finite (States b P) ∧ Finite (bodyStabilizer (bodies P) p) ∧
    Nat.card (Slice b P p)=Nat.card (States b P)*Nat.card (bodyStabilizer (bodies P) p) := by
  letI := finite_slice b P p fin
  exact ⟨Finite.of_surjective _ (meets_slice p trans),
    Finite.of_injective _ (localCopies p base).injective,
    (Nat.card_congr (sliceEquiv p trans)).trans (Nat.card_prod _ _)⟩

end
end SquareHex.MixedMoves.Canonical
#print axioms SquareHex.MixedMoves.Canonical.state_eq
#print axioms SquareHex.MixedMoves.Canonical.localCopies
#print axioms SquareHex.MixedMoves.Canonical.sliceEquiv
#print axioms SquareHex.MixedMoves.Canonical.physical_weights
