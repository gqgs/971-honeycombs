import MarkedMaterialAtomRecovery

namespace SquareHex.MixedMoves.Marked.NativeWalls
open Set Census Census.Geometry Canonical KleinFans Template Internal SquareHex.KleinNearest
noncomputable section
variable {S : Type*} {b : Bool} {T : Table S} {s : S} {ok : Valid b T} {m n : S→Bool}

/-- A component cannot see a change of marks outside an invariant set of states. -/
private theorem track_component (Q : S→Prop) (eq : ∀ a,Q a → m a=n a)
    (close : ∀ a r,Q a → r≠3 ∨ m a=true → Q (T.next a r))
    {x y : FlagLabel T s ok} (hx : Q x.val.1) (p : cluster m x y) :
    Q y.val.1 ∧ cluster n x y := by
  induction p with
  | refl => exact ⟨hx,.refl⟩
  | tail _ e ih =>
    obtain ⟨r,rfl,allow⟩:=e
    exact ⟨close _ _ ih.1 allow,ih.2.tail ⟨r,rfl,allow.imp_right (fun on=>(eq _ ih.1).symm.trans on)⟩⟩

theorem component_agreement (Q : S→Prop) (eq : ∀ a,Q a → m a=n a)
    (close : ∀ a r,Q a → r≠3 ∨ m a=true → Q (T.next a r))
    (x : FlagLabel T s ok) (hx : Q x.val.1) :
    (∀ y,cluster m x y ↔ cluster n x y) ∧ groupedBody m x=groupedBody n x := by
  have both (y) : cluster m x y ↔ cluster n x y :=
    ⟨fun p=>(track_component Q eq close hx p).2,
     fun p=>(track_component Q (fun a h=>(eq a h).symm)
       (fun a r h v=>close a r h (v.imp_right (fun on=>(eq a h).trans on))) hx p).2⟩
  refine ⟨both,?_⟩
  ext p
  exact ⟨fun ⟨y,path,h⟩=>⟨y,(both y).mp path,h⟩,fun ⟨y,path,h⟩=>⟨y,(both y).mpr path,h⟩⟩

end
end SquareHex.MixedMoves.Marked.NativeWalls
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.component_agreement
