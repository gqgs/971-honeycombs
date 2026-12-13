import NativeDevelopedConvexBody
import PhysicalReturnVectorCertificates

namespace SquareHex.MixedMoves.Marked.NativeWalls.MaterialCloud
open Set Census Census.Projective Census.Geometry Census.Geometry.Orientation SquareHex.NativeSites
open FreeInventory.Variable.Polygon KleinFans Template Internal Canonical.ConvexRegions.ReturnCodes
set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section

def unitColumn (j : I4) : Canonical.ConvexRegions.ReturnCodes.V := ⟨1,fun i=>if i=j then (1,0) else (0,0)⟩
private theorem unit_lift (b : Bool) (t j : I4) : lift b t (unitColumn j)=frame b t j := by
  have cf (i : I4) : value b (unitColumn j) i=if i=j then 1 else 0 := by
    by_cases h : i=j <;> simp [value,unitColumn,zval,h]
  simp [lift,combine,cf,ite_smul]

structure Book (k : Nat) where
  vec : Fin k→Canonical.ConvexRegions.ReturnCodes.V
  unit : I4→Fin k
  target : Fin k→Fin 22→Nat

def Book.Correct {k : Nat} (D : Book k) (b : Bool) :=
  (∀ j,D.vec (D.unit j)=unitColumn j) ∧
    ∀ i e,(h : D.target i e<k) → checked b e (D.vec i) (D.vec ⟨_,h⟩)

structure Points (S : Type*) (k : Nat) where
  size : S→Nat
  read : (a : S)→Fin (size a)→Fin k
  site : S→I4→Nat
  back : S→I4→Nat→Nat

def Points.Check {S : Type*} {k : Nat} (P : Points S k) (D : Book k)
    (T : Table S) (m : S→Bool) (letter : S→I4→Fin 22) :=
  (∀ a j,∃ h : P.site a j<P.size a,P.read a ⟨_,h⟩=D.unit j) ∧
  ∀ a r,r≠3 ∨ m a=true → ∀ i : Fin (P.size (T.next a r)),∃ h : P.back a r i.val<P.size a,
    D.target (P.read (T.next a r) i) (letter a r)=(P.read a ⟨_,h⟩).val
instance {S : Type*} [Fintype S] {k : Nat} (P : Points S k) (D : Book k) (T : Table S)
    (m : S→Bool) (letter : S→I4→Fin 22) : Decidable (P.Check D T m letter) := by
  unfold Points.Check;infer_instance

variable {S : Type*} {b : Bool} {T : Table S} {s : S} {ok : Valid b T}
private def pointAt (x : FlagLabel T s ok) (v : Canonical.ConvexRegions.ReturnCodes.V) :=
  linearPlacement x.val.2 (lift b (T.tag x.val.1) v)

private theorem transport (x : FlagLabel T s ok) (r : I4) {v u : Canonical.ConvexRegions.ReturnCodes.V}
    (h : checked b (code b T x.val.1 r) u v) :
    pointAt ((registered b T s ok).cross x r) u=pointAt x v := by
  let e:=code b T x.val.1 r
  change linearPlacement (x.val.2*element b e) (lift b (T.tag (T.next x.val.1 r)) u)=linearPlacement x.val.2 (lift b (T.tag x.val.1) v)
  rw [compose_ray,←(ok x.val.1 r).2.2.2.1,←(ok x.val.1 r).2.1,apply_checked h]

private theorem label_unique {x y : FlagLabel T s ok} (state : x.val.1=y.val.1)
    (cols : ∀ j,pointAt x (unitColumn j)=pointAt y (unitColumn j)) : x=y := by
  have atSite (j) : linearPlacement x.val.2 (frame b (T.tag x.val.1) j)=linearPlacement y.val.2 (frame b (T.tag x.val.1) j) := by
    have e:=cols j
    simp only [pointAt,unit_lift,←state] at e
    exact e
  have linear : motionLift (representation.motion x.val.2)=motionLift (representation.motion y.val.2) :=
    LinearMap.ext_on_range (frame_spans b (T.tag x.val.1)) atSite
  apply Subtype.ext
  apply Prod.ext state
  apply Subtype.ext;apply Equiv.ext
  intro p;apply inject_lift
  exact (motion_lift (representation.motion x.val.2) p).symm.trans
    ((DFunLike.congr_fun linear _).trans (motion_lift (representation.motion y.val.2) p))

/-- Four material site lifts span the Lorentz frame. Their finite list of
possible images bounds the actual lifted flags, including distinct returns
with the same quotient state. -/
theorem finite_component [Finite S] {k : Nat} (P : Points S k) {D : Book k} (ar : D.Correct b)
    {m : S→Bool} {letter : S→I4→Fin 22} (codes : ∀ a r,letter a r=code b T a r)
    (cert : P.Check D T m letter) (x : FlagLabel T s ok) : {y | cluster m x y}.Finite := by
  classical
  let placed (a : FlagLabel T s ok) (i : Fin (P.size a.val.1)) := pointAt a (D.vec (P.read a.val.1 i))
  have slots {y : FlagLabel T s ok} (path : cluster m x y) (i : Fin (P.size y.val.1)) :
        ∃ j : Fin (P.size x.val.1),placed x j=placed y i := by
    induction path with
    | refl=>exact ⟨i,rfl⟩
    | tail _ edge ih=>
      obtain ⟨r,rfl,allow⟩:=edge
      obtain ⟨h,eq⟩:=cert.2 _ r allow i
      obtain ⟨j,prior⟩:=ih ⟨_,h⟩
      refine ⟨j,prior.trans (transport _ r ?_).symm⟩
      rw [←codes]
      have bound := eq ▸ (P.read _ ⟨_,h⟩).isLt
      have mv:=ar.2 _ _ bound
      rw [show (⟨_,bound⟩ : Fin k)=_ from Fin.ext eq] at mv
      exact mv
  let C := {y : FlagLabel T s ok // cluster m x y}
  have sites (y : C) (r : I4) : ∃ i,placed x i=pointAt y.val (unitColumn r) := by
    obtain ⟨h,id⟩:=cert.1 y.val.val.1 r
    obtain ⟨j,e⟩:=slots y.property ⟨_,h⟩
    refine ⟨j,e.trans ?_⟩
    change pointAt _ (D.vec (P.read _ _))=_
    rw [id,ar.1]
  let encode (y : C) : S × (I4→Fin (P.size x.val.1)) := (y.val.val.1,fun j=>(sites y j).choose)
  have inject : Function.Injective encode := by
    intro a c h
    apply Subtype.ext
    apply label_unique (congrArg (fun z : S × (I4→Fin (P.size x.val.1))=>z.1) h)
    intro j
    have same := congrFun (congrArg Prod.snd h) j
    exact (sites a j).choose_spec.symm.trans ((congrArg (placed x) same).trans (sites c j).choose_spec)
  exact Finite.of_injective encode inject

theorem compact_body [Finite S] {k : Nat} (P : Points S k) {D : Book k} (ar : D.Correct b)
    {m : S→Bool} {letter : S→I4→Fin 22} (codes : ∀ a r,letter a r=code b T a r)
    (cert : P.Check D T m letter) (x : FlagLabel T s ok) : IsCompact (groupedBody m x) := by
  have eq : groupedBody m x=⋃ y∈{y | cluster m x y},(registered b T s ok).placed representation (chambers b T) y := by
    ext p;simp [groupedBody]
  rw [eq]
  apply (finite_component P ar codes cert x).isCompact_biUnion
  intro y _
  rw [show (registered b T s ok).placed representation (chambers b T) y=
    flat ⁻¹' cut (atLabel y).ray from Set.ext (domain_label y)]
  exact (atLabel y).compact_body
end
end SquareHex.MixedMoves.Marked.NativeWalls.MaterialCloud
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.MaterialCloud.finite_component
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.MaterialCloud.compact_body
